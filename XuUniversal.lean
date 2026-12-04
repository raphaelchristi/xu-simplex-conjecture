module

public import XuWeights
public import XuOriginal
public import XuExtrema

@[expose] public section

namespace XuUniversal
open TAMA.XuReduction

/-- Yuan Xu's Conjecture 4.4 for the recurrence with the coefficients of Lemma 4.2. -/
theorem conjecture44 : Conjecture44 := by
  intro d hd
  apply (XuExtrema.bound_iff_equal_coordinates d (d-3) 1).mpr
  intro S s h0 h1
  by_cases hsmall : S.card ≤ 11
  · exact XuFaces.xu_bound_on_face_rays hd S hsmall s h0 h1
  · have hlarge : 12 ≤ S.card := by omega
    rw [XuOriginal.balanced_original hd S (by omega) s]
    exact XuWeights.diagonal_bound_large S.card hlarge s h0 h1

/-- The expanded statement makes the dimension, domain, and bound visible. -/
theorem original_bound (d : ℕ) (hd : 6 ≤ d) (x : Fin d → ℝ)
    (hn : ∀ i, 0 ≤ x i) (hs : ∑ i, x i ≤ 1) : |originalT x (d-3)| ≤ 1 :=
  conjecture44 d hd x ⟨hn,hs⟩

end XuUniversal
