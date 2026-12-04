module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

namespace XuSimplified
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem parity_from_five_terms (a y : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1/3)
    (hy : (148798512092 : ℝ)/148550704533 -
      ((20792819856839 : ℝ)/3713767613325)*a^2 ≤ y) :
    1-2*a ≤ y := by
  have hc : (1 : ℝ) ≤ (148798512092 : ℝ)/148550704533 := by norm_num
  have hk : (20792819856839 : ℝ)/3713767613325 ≤ 6 := by norm_num
  have hsq : 0 ≤ a^2 := sq_nonneg a
  have hprod : 0 ≤ a*(1-3*a) := mul_nonneg ha0 (by linarith)
  have hmul := mul_le_mul_of_nonneg_right hk hsq
  nlinarith [hprod, hmul]

end XuSimplified
