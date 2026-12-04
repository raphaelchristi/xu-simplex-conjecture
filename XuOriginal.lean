module

public import XuFaces
public import XuCoefficients
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace XuOriginal
open TAMA.XuReduction XuCoefficients
open scoped BigOperators

private theorem degree_one {d : ℕ} (x : Fin d → ℝ) : elementary x 1 = ∑ k, x k := by
  simp [elementary, Finset.powersetCard_one]

private noncomputable def partialQ {d : ℕ} (x : Fin d → ℝ) (m : ℕ) :=
  1 + ∑ j ∈ Finset.range m, (-1:ℝ)^(j+1)*(R (j+1):ℝ)*elementary x (j+1)

private theorem scaled {d : ℕ} (x : Fin d → ℝ) (n : ℕ) :
    (-1:ℝ)^(n+3)*originalT x n = partialQ x (n+3)-D (∑ i, x i) := by
  induction n with
  | zero =>
    have h1 : R 1 = 2 := by decide +kernel
    have h2 : R 2 = 8 := by decide +kernel
    have h3 : R 3 = 72 := by decide +kernel
    norm_num [partialQ,Finset.sum_range_succ,originalT,D,h1,h2,h3,degree_one]
    ring
  | succ n ih =>
    have he : (paperR (n+4):ℝ) = (R (n+4):ℝ) := by
      exact_mod_cast paperR_eq (n+4) (by omega)
    unfold partialQ at ih ⊢
    change (-1:ℝ)^((n+3)+1)*originalT x (n+1) = 1 + (∑ j ∈ Finset.range ((n+3)+1),
      (-1:ℝ)^(j+1)*(R (j+1):ℝ)*elementary x (j+1)) - D (∑ i, x i)
    rw [Finset.sum_range_succ, originalT, he, pow_succ]
    linear_combination ih

/-- The diagonal used in the large-support estimate has exactly the original
polynomial up to its dimension sign, with Xu's published coefficients. -/
theorem balanced_signed {d : ℕ} (hd : 3 ≤ d) (S : Finset (Fin d))
    (hS : 0 < S.card) (s : ℝ) :
    (-1:ℝ)^d * originalT (fun i => if i ∈ S then s/(S.card:ℝ) else 0) (d-3) =
      diagonalQ S.card s-D s := by
  let t := s/(S.card:ℝ)
  let x : Fin d → ℝ := fun i => if i ∈ S then t else 0
  have hc : (S.card:ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  have hm : ∑ i, x i = s := by
    dsimp [x]
    rw [Fintype.sum_ite_mem S (fun _ => t)]
    simp [t,nsmul_eq_mul,mul_comm,hc]
    field_simp
  have hq : partialQ x d = diagonalQ S.card s := by
    unfold partialQ diagonalQ
    congr 1
    have hk : S.card ≤ d := by simpa using S.card_le_univ
    have hE (j : ℕ) : elementary x j = (S.card.choose j:ℝ)*t^j :=
      XuFaces.elementary_on_face S t j
    simp only [hE]
    symm
    calc
      _ = ∑ j ∈ Finset.range S.card, (-1:ℝ)^(j+1)*(R (j+1):ℝ)*((S.card.choose (j+1):ℝ)*t^(j+1)) := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp [t]
        ring
      _ = _ := by
        apply Finset.sum_subset (Finset.range_mono hk)
        intro j _ h
        have hj : S.card < j+1 := by have := Finset.mem_range.not.mp h; omega
        simp [Nat.choose_eq_zero_of_lt hj]
  have he := scaled x (d-3)
  rwa [show d-3+3=d by omega, hm,hq] at he

theorem balanced_original {d : ℕ} (hd : 6 ≤ d) (S : Finset (Fin d))
    (hS : 0 < S.card) (s : ℝ) :
    |originalT (fun i => if i ∈ S then s/(S.card:ℝ) else 0) (d-3)| =
      |diagonalQ S.card s-D s| := by
  simpa [abs_mul,abs_pow] using congrArg abs (balanced_signed (by omega : 3 ≤ d) S hS s)

end XuOriginal
