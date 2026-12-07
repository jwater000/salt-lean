import Mathlib

/-!
# 대상 1: 정준 방정식 쌍의 무손실 파동 분산

원고: 『물리학에 시공간은 없다』 24장 2.6절 식 6′, 27장 2.3절.

정준 쌍
  ∂ₜn + ∇·(K_θ n ∇θ) = 0,   ∂ₜθ = −μ,   μ = δE/δn
을 균일 배경 (n₀, θ₀) 주위에서 선형화하고 푸리에 모드 e^{i(k·x − ωt)}를 넣으면
(∂ₜ → −iω, ∇ → ik, δμ = (V″(n₀) + K_n k²) δn)
  −iω δn − K_θ n₀ k² δθ = 0
  (V″(n₀) + K_n k²) δn − iω δθ = 0
이 된다. 이 파일은 그 뒤의 대수만 검증한다.
작용에서 오일러-라그랑주 식을 끌어내는 단계와 선형화 단계는 범위 밖이다(손 유도와 SymPy).

기호: `Kθ` = K_θ, `n0` = n₀, `V2` = V″(n₀), `Kn` = K_n, `k` = 파수, `ω` = 각진동수(복소수).
-/

namespace SaltLean.Dispersion

open Complex Matrix

/-- 정준 쌍의 선형 섭동 계수행렬. 미지수 순서는 (δn, δθ). -/
noncomputable def canonicalMatrix (Kθ n0 V2 Kn k : ℝ) (ω : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-I * ω, -((Kθ * n0 * k ^ 2 : ℝ) : ℂ);
     ((V2 + Kn * k ^ 2 : ℝ) : ℂ), -I * ω]

/-- 분산식의 오른쪽: ω² = K_θ n₀ (V″ + K_n k²) k² = (K_θ n₀ V″) k² + (K_θ n₀ K_n) k⁴. -/
def omegaSq (Kθ n0 V2 Kn k : ℝ) : ℝ := Kθ * n0 * (V2 + Kn * k ^ 2) * k ^ 2

theorem omegaSq_expand (Kθ n0 V2 Kn k : ℝ) :
    omegaSq Kθ n0 V2 Kn k = (Kθ * n0 * V2) * k ^ 2 + (Kθ * n0 * Kn) * k ^ 4 := by
  unfold omegaSq; ring

theorem det_canonicalMatrix (Kθ n0 V2 Kn k : ℝ) (ω : ℂ) :
    (canonicalMatrix Kθ n0 V2 Kn k ω).det = (omegaSq Kθ n0 V2 Kn k : ℂ) - ω ^ 2 := by
  rw [canonicalMatrix, Matrix.det_fin_two_of, omegaSq]
  push_cast
  linear_combination ω ^ 2 * I_sq

/-- **분산식.** 0이 아닌 섭동 모드 (δn, δθ)가 존재할 필요충분조건은
ω² = K_θ n₀ (V″ + K_n k²) k² 이다. -/
theorem exists_mode_iff (Kθ n0 V2 Kn k : ℝ) (ω : ℂ) :
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ canonicalMatrix Kθ n0 V2 Kn k ω *ᵥ v = 0) ↔
      ω ^ 2 = (omegaSq Kθ n0 V2 Kn k : ℂ) := by
  rw [Matrix.exists_mulVec_eq_zero_iff, det_canonicalMatrix]
  constructor
  · intro h; linear_combination -h
  · intro h; linear_combination -h

/-- 복소수 ω의 제곱이 음이 아닌 실수이면 ω는 실수다. -/
theorem im_eq_zero_of_sq_eq_nonneg {ω : ℂ} {s : ℝ} (hs : 0 ≤ s) (h : ω ^ 2 = (s : ℂ)) :
    ω.im = 0 := by
  have hsq : ((Real.sqrt s : ℝ) : ℂ) ^ 2 = (s : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt hs]
  have h2 : (ω - (Real.sqrt s : ℂ)) * (ω + (Real.sqrt s : ℂ)) = 0 := by
    linear_combination h - hsq
  rcases mul_eq_zero.mp h2 with h3 | h3
  · have := congrArg Complex.im h3; simpa using this
  · have := congrArg Complex.im h3; simpa using this

/-- 이 파일이 쓰는 부호 조건 아래 분산식의 오른쪽은 음이 아니다. -/
theorem omegaSq_nonneg {Kθ n0 V2 Kn : ℝ} (hc : 0 ≤ Kθ * n0 * V2) (hη : 0 ≤ Kθ * n0 * Kn)
    (k : ℝ) : 0 ≤ omegaSq Kθ n0 V2 Kn k := by
  rw [omegaSq_expand]
  exact add_nonneg (mul_nonneg hc (sq_nonneg k)) (mul_nonneg hη (by positivity))

/-- **감쇠 없는 전파.** K_θ n₀ V″ ≥ 0, K_θ n₀ K_n ≥ 0이면 0이 아닌 모드를 갖는 모든 ω는 실수다.
(충분조건이다. 필요조건을 주장하지 않는다.) -/
theorem real_frequency {Kθ n0 V2 Kn : ℝ} (hc : 0 ≤ Kθ * n0 * V2) (hη : 0 ≤ Kθ * n0 * Kn)
    (k : ℝ) (ω : ℂ)
    (hmode : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ canonicalMatrix Kθ n0 V2 Kn k ω *ᵥ v = 0) :
    ω.im = 0 :=
  im_eq_zero_of_sq_eq_nonneg (omegaSq_nonneg hc hη k) ((exists_mode_iff _ _ _ _ _ _).mp hmode)

/-- **파동이 실제로 존재한다.** K_θ n₀ V″ > 0, K_θ n₀ K_n ≥ 0이고 k ≠ 0이면
양의 실수 진동수 ω를 갖는 0이 아닌 모드가 있다. -/
theorem exists_propagating_mode {Kθ n0 V2 Kn : ℝ} (hc : 0 < Kθ * n0 * V2)
    (hη : 0 ≤ Kθ * n0 * Kn) {k : ℝ} (hk : k ≠ 0) :
    ∃ ω : ℝ, 0 < ω ∧
      ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ canonicalMatrix Kθ n0 V2 Kn k (ω : ℂ) *ᵥ v = 0 := by
  have hpos : 0 < omegaSq Kθ n0 V2 Kn k := by
    rw [omegaSq_expand]
    have hk2 : 0 < k ^ 2 := by positivity
    exact add_pos_of_pos_of_nonneg (mul_pos hc hk2) (mul_nonneg hη (by positivity))
  refine ⟨Real.sqrt (omegaSq Kθ n0 V2 Kn k), Real.sqrt_pos.mpr hpos, ?_⟩
  rw [exists_mode_iff, ← ofReal_pow, Real.sq_sqrt hpos.le]

/-! ## 대조: 확산형 쌍

∂ₜn = ∇·(M n ∇μ), ∂ₜθ = −μ 를 같은 방식으로 선형화하면
  (−iω + M n₀ k² g) δn = 0,   g δn − iω δθ = 0,   g = V″ + K_n k²
이다. 이 경우 0이 아닌 실수 ω, 곧 전파하는 파동은 없다.
-/

/-- 확산형 쌍의 선형 섭동 계수행렬. 미지수 순서는 (δn, δθ). `M` = 이완 이동도 M_mob. -/
noncomputable def diffusiveMatrix (M n0 V2 Kn k : ℝ) (ω : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-I * ω + ((M * n0 * k ^ 2 * (V2 + Kn * k ^ 2) : ℝ) : ℂ), 0;
     ((V2 + Kn * k ^ 2 : ℝ) : ℂ), -I * ω]

/-- **확산형에는 전파 모드가 없다.** 실수 ω에서 0이 아닌 모드가 있으면 ω = 0이다. -/
theorem diffusive_no_real_wave (M n0 V2 Kn k ω : ℝ)
    (hmode : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ diffusiveMatrix M n0 V2 Kn k (ω : ℂ) *ᵥ v = 0) :
    ω = 0 := by
  rw [Matrix.exists_mulVec_eq_zero_iff, diffusiveMatrix, Matrix.det_fin_two_of] at hmode
  simp only [zero_mul, sub_zero] at hmode
  rcases mul_eq_zero.mp hmode with h | h
  · have := congrArg Complex.im h
    rw [Complex.add_im, Complex.ofReal_im, Complex.zero_im] at this
    simpa using this
  · have := congrArg Complex.im h
    simpa using this

/-- **확산형의 근은 0 또는 순허수다.** 0이 아닌 모드를 갖는 복소 ω는 ω = 0이거나
ω = −i M n₀ k² (V″ + K_n k²) 이다. 곧 확산형에는 감쇠(또는 증폭)만 있고 진동하는 전파가 없다. -/
theorem diffusive_roots (M n0 V2 Kn k : ℝ) (ω : ℂ)
    (hmode : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ diffusiveMatrix M n0 V2 Kn k ω *ᵥ v = 0) :
    ω = 0 ∨ ω = -I * ((M * n0 * k ^ 2 * (V2 + Kn * k ^ 2) : ℝ) : ℂ) := by
  rw [Matrix.exists_mulVec_eq_zero_iff, diffusiveMatrix, Matrix.det_fin_two_of] at hmode
  simp only [zero_mul, sub_zero] at hmode
  rcases mul_eq_zero.mp hmode with h | h
  · right; linear_combination I * h + ω * I_sq
  · left; linear_combination I * h + ω * I_sq

end SaltLean.Dispersion
