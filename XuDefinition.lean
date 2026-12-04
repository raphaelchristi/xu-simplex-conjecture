module

public import XuUniversal

@[expose] public section

/-! A second formalization starts directly from the barycentric recurrence in
Definition 4.1. Its coefficients do not depend on the closed form of Lemma 4.2. -/
namespace XuDefinition
open TAMA.XuReduction
open scoped BigOperators

private theorem diagonal_at_one (r : ℕ) (hr : 0 < r) : diagonalQ r 1 = (-1:ℝ)^r := by
  rw [← XuWeights.signed_weight r hr 1]
  have hw (q : ℕ) : weight r q 1 = if q = r then 1 else 0 := by
    unfold weight
    split_ifs <;> simp
  simp [hw,mul_ite]

/-- The equal allocation of unit mass has Xu-polynomial value exactly one. -/
theorem at_barycenter (d : ℕ) (hd : 3 ≤ d) : originalT (fun _ : Fin d => 1/(d:ℝ)) (d-3) = 1 := by
  have H := XuOriginal.balanced_signed hd (Finset.univ : Finset (Fin d)) (by simpa using (show 0 < d by omega)) 1
  simp [diagonal_at_one d (by omega),D] at H
  exact (mul_left_cancel₀ (pow_ne_zero d (by norm_num : (-1:ℝ) ≠ 0)) (by simpa using H :
    (-1:ℝ)^d * originalT (fun _ : Fin d => 1/(d:ℝ)) (d-3) = (-1:ℝ)^d*1))

private theorem coefficient_normalized (k : ℕ) :
    (paperR (k+4):ℝ) = ((k+4:ℕ):ℝ)^(k+4) *
      (originalT (fun _ : Fin (k+4) => 1/((k+4:ℕ):ℝ)) k + 1) := by
  let d := k+4
  let t := 1/(d:ℝ)
  have hd : 3 ≤ d := by dsimp [d]; omega
  have he : elementary (fun _ : Fin d => t) d = t^d := by
    simpa using XuFaces.elementary_on_face (Finset.univ : Finset (Fin d)) t d
  have H := at_barycenter d hd
  change originalT (fun _ : Fin d => t) (k+1) = 1 at H
  rw [originalT,he] at H
  have hp : (d:ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  dsimp [t] at H
  rw [one_div,inv_pow,← div_eq_mul_inv] at H
  have he' := (div_eq_iff (pow_ne_zero d hp)).mp (show (paperR d:ℝ)/(d:ℝ)^d =
      originalT (fun _ : Fin d => 1/(d:ℝ)) k+1 by
        rw [one_div]; change (paperR (k+4):ℝ) / (d:ℝ)^d = _
        linarith only [H])
  simpa [d,mul_comm] using he'

/-- Number of recursion steps above degree three is the first argument. -/
noncomputable def normalizedT : (n : ℕ) → {d : ℕ} → (Fin d → ℝ) → ℝ
  | 0, _, x => 72*elementary x 3 - 4*elementary x 1 + 4*(elementary x 1)^2 - 8*elementary x 2 + 1
  | k+1, _, x =>
    ((k+4:ℕ):ℝ)^(k+4) * (normalizedT k (fun _ : Fin (k+4) => 1/((k+4:ℕ):ℝ))+1) *
      elementary x (k+4) - normalizedT k x

theorem agrees (n : ℕ) {d : ℕ} (x : Fin d → ℝ) : normalizedT n x = originalT x n := by
  induction n generalizing d with
  | zero => rfl
  | succ k ih => simp only [normalizedT,originalT,ih,← coefficient_normalized]

/-- Conjecture 4.4 stated directly for the original normalized recurrence. -/
theorem conjecture44 (d : ℕ) (hd : 6 ≤ d) (x : Fin d → ℝ)
    (hn : ∀ i, 0 ≤ x i) (hs : ∑ i, x i ≤ 1) : |normalizedT (d-3) x| ≤ 1 := by
  rw [agrees]
  exact XuUniversal.original_bound d hd x hn hs

/-- The upper bound is sharp on the closed simplex; the barycentre attains it. -/
theorem maximum_one (d : ℕ) (hd : 6 ≤ d) :
    IsGreatest ((fun x : Fin d → ℝ => |normalizedT (d-3) x|) '' {x | Simplex x}) 1 := by
  constructor
  · refine ⟨fun _ => 1/(d:ℝ), ⟨fun _ => by positivity, ?_⟩, ?_⟩
    · have hp : (d:ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      simp [nsmul_eq_mul,hp]
    · change |normalizedT (d-3) (fun _ : Fin d => 1/(d:ℝ))| = 1
      rw [agrees,at_barycenter d (by omega),abs_one]
  · rintro _ ⟨x,hx,rfl⟩
    exact conjecture44 d hd x hx.1 hx.2

end XuDefinition
