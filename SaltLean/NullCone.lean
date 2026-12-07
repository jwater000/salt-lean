import Mathlib

/-!
# 대상 2a: 빛원뿔 조건에서 χₛ = 1, β₂ = 1/2, δ₂ = 1/4 − Λₛ/8

원고: 『물리학에 시공간은 없다』 24장 5.3절, 25장 4.1절, 27장 6.3절.
계산 노트: `principleofphysics/docs/calc-null-cone-raychaudhuri-salt-2026-12-01.md` 2.2~2.3절.

정적 등방 유효 계량 ds² = −A(r)² dt² + B(r)² (dr² + r² dΩ²) (c = 1)에서
u = m/r (m = GM/c²),
  A = 1 − u + β₂u² + a₃u³ + …,   B = 1 + χₛu + δ₂u² + c₃u³ + …
로 전개한다.

## 이 파일이 검증하는 것
1. 1부: 차수별 빛원뿔 리치 수축 계수(아래 정의)에 조건을 걸면 계수가 유일하게 정해진다.
2. 2부: 정확한 등방 슈바르츠실트 A, B에서 정확 수축식 두 개가 r > m/2에서 0이다.
   도함수는 mathlib의 `HasDerivAt`으로 검증한다.

## 범위 밖(가정으로 둔 것)
- 계량에서 정확 수축식 `Rrad`, `Rtan`을 끌어내는 리치 텐서 계산. SymPy 결과(계산 노트 2.2절)를 그대로 쓴다.
- 정확 수축식을 u로 전개해 차수별 계수 `rad1`·`tan1`·`rad2`·`tan2`·`rad3`·`tan3`를 얻는 단계. SymPy 결과(계산 노트 2.3절 표)를 그대로 쓴다.
- 두 물리 가정. 이 파일에서는 정리의 가설로 드러난다.
  (P1) 1PN 차수(r⁻³)에는 어떤 정적 장의 에너지도 기여하지 않는다. → `rad1 = 0`, `tan1 = 0`
  (P2) 정적 구대칭 상태장의 에너지는 접선 영벡터 수축에 0을 준다. → `tan2 = 0`
  방사 2PN 수축에는 밀도 경사 에너지가 들어갈 수 있다고 보고 무차원 계수 Λₛ로 둔다. → `rad2 = Λₛ`

이 정리가 보이는 것은 「이 가정 아래 계수가 유일하다」이다. 계량이 자연을 맞게 그리는지는 범위 밖이다.
-/

namespace SaltLean.NullCone

/-! ## 1부: 차수별 계수 조건에서 PPN 계수 유도 -/

/-- 방사형 수축의 1PN 계수(곱해진 GM/(c²r³) 단위). 계산 노트 2.3절 표. -/
def rad1 (χ : ℝ) : ℝ := -2 * (χ - 1)
/-- 접선형 수축의 1PN 계수. -/
def tan1 (χ : ℝ) : ℝ := χ - 1
/-- 방사형 수축의 2PN 계수(곱해진 G²M²/(c⁴r⁴) 단위). -/
def rad2 (χ β₂ δ₂ : ℝ) : ℝ := -2 * (2 * β₂ - 4 * χ ^ 2 + 3 * χ + 4 * δ₂ - 1)
/-- 접선형 수축의 2PN 계수. -/
def tan2 (χ β₂ : ℝ) : ℝ := 4 * β₂ - 3 * χ ^ 2 + 2 * χ - 1
/-- 방사형 수축의 3PN 계수(곱해진 G³M³/(c⁶r⁵) 단위). -/
def rad3 (χ β₂ δ₂ a₃ c₃ : ℝ) : ℝ :=
  -2 * (3 * a₃ - 6 * β₂ * χ + 3 * β₂ + 9 * c₃ + 10 * χ ^ 3 - 6 * χ ^ 2 - 19 * χ * δ₂
    + 3 * χ + 4 * δ₂ - 1)
/-- 접선형 수축의 3PN 계수. -/
def tan3 (χ β₂ δ₂ a₃ c₃ : ℝ) : ℝ :=
  9 * a₃ - 8 * β₂ * χ + 5 * β₂ - 3 * c₃ + 6 * χ ^ 3 - 3 * χ ^ 2 - 3 * χ * δ₂ + 2 * χ
    + 2 * δ₂ - 1

/-- **1PN.** 가정 (P1) 아래 공간 몫 계수는 χₛ = 1 하나뿐이다.
(방사·접선 어느 한쪽 조건만으로도 충분하다.) -/
theorem chi_eq_one {χ : ℝ} (h : rad1 χ = 0) : χ = 1 := by
  unfold rad1 at h; linarith

/-- 접선 조건만으로도 같은 결론이 나온다. -/
theorem chi_eq_one_of_tan {χ : ℝ} (h : tan1 χ = 0) : χ = 1 := by
  unfold tan1 at h; linarith

/-- **2PN.** 가정 (P1), (P2)와 방사 2PN 수축 = Λₛ 아래
χₛ = 1, β₂ = 1/2(PPN β = 1), δ₂ = 1/4 − Λₛ/8 이다. -/
theorem ppn_coefficients {χ β₂ δ₂ Λ : ℝ}
    (h1 : rad1 χ = 0) (h2t : tan2 χ β₂ = 0) (h2r : rad2 χ β₂ δ₂ = Λ) :
    χ = 1 ∧ β₂ = 1 / 2 ∧ δ₂ = 1 / 4 - Λ / 8 := by
  have hχ := chi_eq_one h1
  subst hχ
  unfold tan2 at h2t
  unfold rad2 at h2r
  have hβ : β₂ = 1 / 2 := by linarith
  subst hβ
  exact ⟨rfl, rfl, by linarith⟩

/-- PPN β와의 관계: g₀₀ = −A² = −1 + 2u − (1 + 2β₂)u² + … 이므로 β_PPN = 1/2 + β₂ = 1. -/
theorem beta_ppn_eq_one {β₂ : ℝ} (h : β₂ = 1 / 2) : 1 / 2 + β₂ = 1 := by
  rw [h]; norm_num

/-- **진공 3PN.** 매듭 바깥이 완전한 진공(Λₛ = 0, 3PN 수축도 0)이면
a₃ = −1/4, c₃ = 0 이다. 이 값이 등방 슈바르츠실트 A, B의 u³ 계수와 같다는 대응(A = 1 − u + u²/2 − u³/4 + …,
B = 1 + u + u²/4)은 이 파일 밖의 급수 전개(SymPy)다. -/
theorem vacuum_3pn {χ β₂ δ₂ a₃ c₃ : ℝ}
    (h1 : rad1 χ = 0) (h2t : tan2 χ β₂ = 0) (h2r : rad2 χ β₂ δ₂ = 0)
    (h3r : rad3 χ β₂ δ₂ a₃ c₃ = 0) (h3t : tan3 χ β₂ δ₂ a₃ c₃ = 0) :
    a₃ = -1 / 4 ∧ c₃ = 0 := by
  obtain ⟨hχ, hβ, hδ⟩ := ppn_coefficients h1 h2t h2r
  subst hχ; subst hβ
  have hδ' : δ₂ = 1 / 4 := by rw [hδ]; ring
  subst hδ'
  unfold rad3 at h3r
  unfold tan3 at h3t
  constructor <;> linarith

/-! ## 2부: 정확한 등방 슈바르츠실트 해의 확인

A = (1 − u/2)/(1 + u/2) = (2r − m)/(2r + m),  B = (1 + u/2)² = (2r + m)²/(4r²).
-/

/-- 시계 몫 A(r). -/
noncomputable def A (m : ℝ) : ℝ → ℝ := fun r => (2 * r - m) / (2 * r + m)
/-- A′(r). -/
noncomputable def A1 (m : ℝ) : ℝ → ℝ := fun r => 4 * m / (2 * r + m) ^ 2
/-- A″(r). -/
noncomputable def A2 (m : ℝ) : ℝ → ℝ := fun r => -(16 * m) / (2 * r + m) ^ 3
/-- 공간 몫 B(r). -/
noncomputable def B (m : ℝ) : ℝ → ℝ := fun r => (2 * r + m) ^ 2 / (4 * r ^ 2)
/-- B′(r). -/
noncomputable def B1 (m : ℝ) : ℝ → ℝ := fun r => -(m * (2 * r + m)) / (2 * r ^ 3)
/-- B″(r). -/
noncomputable def B2 (m : ℝ) : ℝ → ℝ := fun r => m * (4 * r + 3 * m) / (2 * r ^ 4)

section Derivatives

variable {m r : ℝ}

private theorem hasDerivAt_lin (c : ℝ) (r : ℝ) : HasDerivAt (fun x : ℝ => 2 * x + c) 2 r := by
  simpa using ((hasDerivAt_id r).const_mul 2).add_const c

theorem hasDerivAt_A (h : 2 * r + m ≠ 0) : HasDerivAt (A m) (A1 m r) r := by
  have hn : HasDerivAt (fun x : ℝ => 2 * x - m) 2 r := by
    simpa using ((hasDerivAt_id r).const_mul 2).sub_const m
  have := hn.div (hasDerivAt_lin m r) h
  convert this using 1
  · funext x; simp only [A, Pi.div_apply]
  · simp only [A1]
    field_simp
    ring

theorem hasDerivAt_A1 (h : 2 * r + m ≠ 0) : HasDerivAt (A1 m) (A2 m r) r := by
  have := (hasDerivAt_const r (4 * m)).div ((hasDerivAt_lin m r).pow 2) (pow_ne_zero 2 h)
  convert this using 1
  · funext x; simp only [A1, Pi.div_apply, Pi.pow_apply]
  · simp only [A2]
    norm_num
    field_simp
    ring

theorem hasDerivAt_B (hr : r ≠ 0) : HasDerivAt (B m) (B1 m r) r := by
  have hd : HasDerivAt (fun x : ℝ => 4 * x ^ 2) (4 * (2 * r)) r := by
    simpa using ((hasDerivAt_id r).pow 2).const_mul 4
  have := ((hasDerivAt_lin m r).pow 2).div hd (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr))
  convert this using 1
  · funext x; simp only [B, Pi.div_apply, Pi.pow_apply]
  · simp only [B1]
    norm_num
    field_simp
    ring

theorem hasDerivAt_B1 (hr : r ≠ 0) : HasDerivAt (B1 m) (B2 m r) r := by
  have hn : HasDerivAt (fun x : ℝ => -(m * (2 * x + m))) (-(m * 2)) r :=
    ((hasDerivAt_lin m r).const_mul m).neg
  have hd : HasDerivAt (fun x : ℝ => 2 * x ^ 3) (2 * (3 * r ^ 2)) r := by
    simpa using ((hasDerivAt_id r).pow 3).const_mul 2
  have := hn.div hd (mul_ne_zero (by norm_num) (pow_ne_zero 3 hr))
  convert this using 1
  · funext x; simp only [B1, Pi.div_apply]
  · simp only [B2]
    field_simp
    ring

end Derivatives

/-- 방사형 영벡터 리치 수축의 정확식(계산 노트 2.2절, SymPy).
인자: 반지름 r, A, A′, B, B′, B″의 값. -/
noncomputable def Rrad (r a a1 b b1 b2 : ℝ) : ℝ :=
  -2 * b2 / b ^ 3 + 2 * b1 ^ 2 / b ^ 4 + 2 * a1 * b1 / (a * b ^ 3) - 2 * b1 / (r * b ^ 3)
    + 2 * a1 / (r * a * b ^ 2)

/-- 접선형 영벡터 리치 수축의 정확식(계산 노트 2.2절, SymPy).
인자: 반지름 r, A, A′, A″, B, B′, B″의 값. -/
noncomputable def Rtan (r a a1 a2 b b1 b2 : ℝ) : ℝ :=
  (r * b * a2 - r * a * b2 + b * a1 - 3 * a * b1) / (r * a * b ^ 3)

/-- **슈바르츠실트, 방사형.** r > m/2 (곧 u < 2, A > 0)에서 방사 수축은 0이다. -/
theorem schwarzschild_Rrad_zero {m r : ℝ} (hm : 0 < m) (hr : m / 2 < r) :
    Rrad r (A m r) (A1 m r) (B m r) (B1 m r) (B2 m r) = 0 := by
  have hr0 : r ≠ 0 := (by linarith : (0 : ℝ) < r).ne'
  have hp : 2 * r + m ≠ 0 := (by linarith : (0 : ℝ) < 2 * r + m).ne'
  have hmi : 2 * r - m ≠ 0 := (by linarith : (0 : ℝ) < 2 * r - m).ne'
  simp only [Rrad, A, A1, B, B1, B2]
  field_simp
  ring

/-- **슈바르츠실트, 접선형.** r > m/2에서 접선 수축은 0이다. -/
theorem schwarzschild_Rtan_zero {m r : ℝ} (hm : 0 < m) (hr : m / 2 < r) :
    Rtan r (A m r) (A1 m r) (A2 m r) (B m r) (B1 m r) (B2 m r) = 0 := by
  have hr0 : r ≠ 0 := (by linarith : (0 : ℝ) < r).ne'
  have hp : 2 * r + m ≠ 0 := (by linarith : (0 : ℝ) < 2 * r + m).ne'
  have hmi : 2 * r - m ≠ 0 := (by linarith : (0 : ℝ) < 2 * r - m).ne'
  simp only [Rtan, A, A1, A2, B, B1, B2]
  field_simp
  ring

end SaltLean.NullCone
