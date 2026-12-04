module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

@[expose] public section

namespace TAMA.XuReduction

open scoped BigOperators

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def D (s : ℝ) : ℝ := 2*(1-s)*(1-2*s)

-- This verifies the LAST inequality in the parity argument, given its inputs.
theorem xu_from_parity (s Q O : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hQlo : -1 ≤ Q) (hQhi : Q ≤ 1)
    (hQsmall : s ≤ 1/2 → 1 - 2*s ≤ Q)
    (hQeq : Q = 1 - 2*O)
    (hOdd : 1/2 ≤ s → (1-s)*(2*s-1) ≤ O) : |Q - D s| ≤ 1 := by
  unfold D
  apply abs_le.mpr
  have hs' : 0 ≤ 1-s := by linarith
  by_cases h : s ≤ 1/2
  · have hprod := mul_nonneg hs' (show 0 ≤ 1-2*s by linarith)
    have hprod' := mul_nonneg hs0 hs'
    constructor <;> nlinarith [hQsmall h, hprod, hprod']
  · have h' : 1/2 ≤ s := by linarith
    have hprod := mul_nonpos_of_nonneg_of_nonpos hs' (show 1-2*s ≤ 0 by linarith)
    constructor <;> nlinarith [hOdd h', hprod]

-- General constants and symmetric elementary polynomials.
def R (d : ℕ) : ℕ :=
  d * ((List.range (d+1)).map (fun q => Nat.choose d q * q^(d-1))).sum

def paperR (d : ℕ) : ℤ :=
  if d = 3 then 72 else
    (d : ℤ) * (((List.range (d+1)).drop 4).map (fun (k : ℕ) =>
      (k : ℤ)^(d-3) * (Nat.choose d k : ℤ) *
        ((-1 : ℤ)^k * (9*(k : ℤ)^2 - 32*(k : ℤ) + 24) + (k : ℤ)^2))).sum

noncomputable def elementary {d : ℕ} (x : Fin d → ℝ) (j : ℕ) : ℝ :=
  ((Finset.univ : Finset (Fin d)).powersetCard j).sum (fun S => S.prod x)

-- Xu polynomial in ambient d, with recursion index k (corresponding to degree k+3).
noncomputable def originalT {d : ℕ} (x : Fin d → ℝ) : ℕ → ℝ
  | 0 => 72 * elementary x 3 - 4 * elementary x 1 +
      4 * (elementary x 1)^2 - 8 * elementary x 2 + 1
  | k+1 => (paperR (k+4) : ℝ) * elementary x (k+4) - originalT x k

noncomputable def diagonalQ (r : ℕ) (s : ℝ) : ℝ :=
  1 + (Finset.range r).sum (fun j =>
    (-1 : ℝ)^(j+1) * (R (j+1) : ℝ) * (Nat.choose r (j+1) : ℝ) *
      (s / (r : ℝ))^(j+1))

noncomputable def weight (r q : ℕ) (s : ℝ) : ℝ :=
  if q = r then s^r else
    (Nat.choose r q : ℝ) * (1-s) * ((q : ℝ)*s/(r : ℝ))^q *
    (1-(q : ℝ)*s/(r : ℝ))^(r-q-1)

noncomputable def oddMass (r : ℕ) (s : ℝ) : ℝ :=
  ((Finset.range (r+1)).filter (fun q => q % 2 = 1)).sum (fun q => weight r q s)

def Simplex {d : ℕ} (x : Fin d → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ 1

def Conjecture44 : Prop :=
  ∀ d : ℕ, 6 ≤ d → ∀ x : Fin d → ℝ, Simplex x → |originalT x (d-3)| ≤ 1

end TAMA.XuReduction
