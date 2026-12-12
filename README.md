# salt-lean

[![Lean build](https://github.com/jwater000/salt-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/jwater000/salt-lean/actions/workflows/lean.yml)

『물리학에 시공간은 없다』(SALT 이론)의 핵심 유도 두 개를 Lean 4로 기계 검증한 저장소다.

- Lean `v4.36.0`, mathlib `v4.36.0`
- 재현: `lake exe cache get && lake build`
- Lean이 검증하지 않은 단계(리치 수축식과 그 급수 계수)의 SymPy 검산: `python sympy/verify_salt_null_raychaudhuri.py`
- `sorry`·`axiom` 없음. 정리들은 Lean 표준 공리(propext, Classical.choice, Quot.sound)만 쓴다(`#print axioms`로 확인).

## 무엇을 증명했나

### 1. 정준 방정식 쌍의 무손실 파동 분산 (`SaltLean/Dispersion.lean`)

책 24장 2.6절 식 6′, 27장 2.3절.

| 정리 | 내용 |
| --- | --- |
| `exists_mode_iff` | 선형 섭동에 0이 아닌 모드가 있을 필요충분조건은 ω² = K_θ n₀ (V″ + K_n k²) k² |
| `real_frequency` | K_θ n₀ V″ ≥ 0, K_θ n₀ K_n ≥ 0이면 모드를 갖는 ω는 모두 실수(감쇠 없음). 충분조건 |
| `exists_propagating_mode` | K_θ n₀ V″ > 0, K_θ n₀ K_n ≥ 0, k ≠ 0이면 양의 실수 ω를 갖는 모드가 있다 |
| `diffusive_no_real_wave` | 확산형 쌍에서는 실수 ω에 모드가 있으면 ω = 0(전파하는 파동 없음) |
| `diffusive_roots` | 확산형 쌍의 근은 ω = 0 또는 ω = −i M n₀ k² (V″ + K_n k²) (순허수, 감쇠만) |

범위 밖: 작용에서 오일러-라그랑주 식을 끌어내는 단계와 선형화·푸리에 변환 단계(손 유도·SymPy). 계수행렬은 모드 e^{i(k·x − ωt)} 규약으로 정의했다.

### 2. 빛원뿔 조건에서 PPN 계수 (`SaltLean/NullCone.lean`)

책 24장 5.3절, 25장 4.1절, 27장 6.3절.

| 정리 | 내용 |
| --- | --- |
| `chi_eq_one`, `chi_eq_one_of_tan` | 1PN 방사 또는 접선 수축이 0이면 χₛ = 1 |
| `ppn_coefficients` | 1PN = 0, 2PN 접선 = 0, 2PN 방사 = Λₛ이면 χₛ = 1, β₂ = 1/2, δ₂ = 1/4 − Λₛ/8 |
| `vacuum_3pn` | 완전 진공(2PN·3PN 수축 모두 0)이면 a₃ = −1/4, c₃ = 0 |
| `hasDerivAt_A` 등 4개 | 등방 슈바르츠실트 A, B의 1·2계 도함수 |
| `schwarzschild_Rrad_zero`, `schwarzschild_Rtan_zero` | r > m/2 (m = GM/c²)에서 두 정확 수축식이 0 |

범위 밖, 곧 가정으로 둔 것:

- 계량에서 리치 수축식을 끌어내는 계산과, 그 식을 u로 전개한 차수별 계수. SymPy 결과를 정의로 옮겼다(`sympy/verify_salt_null_raychaudhuri.py`로 재현).
- 물리 가정 두 개. 정리의 가설로 드러난다.
  - (P1) 1PN 차수에는 정적 장의 에너지가 기여하지 않는다.
  - (P2) 정적 상태장의 에너지는 접선 영벡터 수축에 0을 준다.

따라서 이 저장소가 보이는 것은 「이 가정 아래 계수가 유일하다」이다. 계량이 자연을 맞게 그리는지는 관측이 가린다.

## 이용 조건

이 저장소의 코드와 문서는 [Apache License 2.0](LICENSE)으로 공개한다. 고쳐 쓰고 다시 배포할 수 있다. 그때는 저작권 표시와 `NOTICE`를 남기고, 고친 파일에는 고쳤다는 사실을 적어야 한다.

『물리학에 시공간은 없다』의 본문과 SALT 논문에는 이 조건이 적용되지 않는다.

Licensed under the Apache License, Version 2.0. The book and the SALT papers are not covered.
