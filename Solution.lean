module

public import XuDefinition

@[expose] public section

open scoped BigOperators

namespace XuSimplex

/-- The elementary symmetric polynomial of degree j. -/
noncomputable def elementary {d : ℕ} (x : Fin d → ℝ) (j : ℕ) : ℝ :=
  ((Finset.univ : Finset (Fin d)).powersetCard j).sum (fun S => S.prod x)

/-- Xu’s Definition 4.1 with n recursion steps above degree three. -/
noncomputable def T : (n : ℕ) → {d : ℕ} → (Fin d → ℝ) → ℝ
  | 0, _, x => 72*elementary x 3 - 4*elementary x 1 + 4*(elementary x 1)^2 - 8*elementary x 2 + 1
  | k+1, _, x =>
    ((k+4:ℕ):ℝ)^(k+4) * (T k (fun _ : Fin (k+4) => 1/((k+4:ℕ):ℝ))+1) *
      elementary x (k+4) - T k x

private theorem agrees (n : ℕ) {d : ℕ} (x : Fin d → ℝ) : T n x = XuDefinition.normalizedT n x := by
  induction n generalizing d with
  | zero => rfl
  | succ k ih => simp only [T, XuDefinition.normalizedT, ih]; rfl

/-- Xu (2004), Conjecture 4.4 on the closed positive simplex. -/
theorem uniform_bound (d : ℕ) (hd : 6 ≤ d) (x : Fin d → ℝ)
    (hn : ∀ i, 0 ≤ x i) (hs : ∑ i, x i ≤ 1) : |T (d-3) x| ≤ 1 := by
  rw [agrees]
  exact XuDefinition.conjecture44 d hd x hn hs

end XuSimplex
