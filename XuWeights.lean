module

public import XuCoefficients
public import XuLarge
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace XuWeights
open TAMA.XuReduction XuCoefficients
open scoped BigOperators
set_option maxHeartbeats 1500000

private theorem binomial_column (N k : ℕ) (z : ℝ) :
    (∑ j ∈ Finset.range (N+1), (N.choose j:ℝ)*(j.choose k:ℝ)*z^j) =
      (N.choose k:ℝ)*z^k*(1+z)^(N-k) := by
  by_cases h : k ≤ N
  · conv_lhs => rw [show N+1 = k+(N-k+1) by omega,Finset.sum_range_add]
    have hz : ∑ j ∈ Finset.range k, (N.choose j:ℝ)*(j.choose k:ℝ)*z^j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj)]
    rw [hz,zero_add,add_comm 1 z,add_pow,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hc := Nat.choose_mul (n := N) (show k ≤ k+j by omega)
    have H : (N.choose (k+j):ℝ)*((k+j).choose k:ℝ) =
        (N.choose k:ℝ)*((N-k).choose j:ℝ) := by
      exact_mod_cast (by simpa using hc : N.choose (k+j)*(k+j).choose k=N.choose k*(N-k).choose j)
    rw [H,pow_add]
    simp
    ring
  · have hn := Nat.lt_of_not_ge h
    rw [Nat.choose_eq_zero_of_lt hn]
    simp only [Nat.cast_zero,zero_mul]
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp [Nat.choose_eq_zero_of_lt (show j < k by omega)]

private noncomputable def col (N q : ℕ) (z : ℝ) :=
  ∑ j ∈ Finset.range (N+1), (N.choose j:ℝ)*((j+1).choose q:ℝ)*z^j

private theorem column_succ (N k : ℕ) (z : ℝ) : col N (k+1) z =
    (N.choose k:ℝ)*z^k*(1+z)^(N-k) +
    (N.choose (k+1):ℝ)*z^(k+1)*(1+z)^(N-(k+1)) := by
  unfold col
  rw [← binomial_column,← binomial_column, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.choose_succ_succ,Nat.cast_add]
  ring

private theorem sign_neg (k : ℕ) (x : ℝ) : (-1:ℝ)^k*(-x)^k=x^k := by rw [← mul_pow]; simp

private theorem weight_column (N q : ℕ) (hq : q ≤ N+1) (t : ℝ) :
    weight (N+1) q (((N:ℝ)+1)*t) =
      (if q=0 then 1 else 0) - ((N:ℝ)+1)*t*(-1)^q*col N q (-(q:ℝ)*t) := by
  have RN : (N:ℝ)+1 ≠ 0 := by positivity
  have scale (q : ℕ) : (q:ℝ)*(((N:ℝ)+1)*t)/((N:ℝ)+1) = (q:ℝ)*t := by field_simp <;> ring
  cases q with
  | zero =>
    have hc : col N 0 0 = 1 := by
      unfold col
      simp [zero_pow_eq,Finset.sum_ite_eq,Finset.sum_ite_eq',mul_ite]
    simp [weight, hc]
  | succ k =>
    let x := ((k:ℝ)+1)*t
    let b := 1-x
    have hb : 1 + -x = b := by dsimp [b]; ring
    have hneg : -((k+1:ℕ):ℝ)*t = -x := by dsimp [x]; push_cast; ring
    have hc : -(((N:ℝ)+1)*t*(-1)^(k+1)*col N (k+1) (-x)) =
        (((N:ℝ)+1)*(N.choose k:ℝ))*t*x^k*b^(N-k) -
        (((N:ℝ)+1)*(N.choose (k+1):ℝ))*t*x^(k+1)*b^(N-(k+1)) := by
      rw [column_succ,hb]
      have hsg : (-1:ℝ)^(k+1)*(-x)^k = -x^k := by
        rw [pow_succ]; linear_combination -(sign_neg k x)
      calc
        _ = -(((N:ℝ)+1)*t)*((N.choose k:ℝ)*((-1:ℝ)^(k+1)*(-x)^k)*b^(N-k) +
          (N.choose (k+1):ℝ)*((-1:ℝ)^(k+1)*(-x)^(k+1))*b^(N-(k+1))) := by ring
        _ = _ := by rw [hsg,sign_neg]; ring
    simp only [Nat.succ_ne_zero,if_false,zero_sub,hneg,hc]
    rcases eq_or_lt_of_le hq with he|hl
    · have e : k=N := by omega
      subst k
      simp [weight,x,pow_succ]
      ring
    · have e1 : ((N:ℝ)+1)*(N.choose k:ℝ) = ((N+1).choose (k+1):ℝ)*((k:ℝ)+1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq N k
      have e2 : ((N:ℝ)+1)*(N.choose (k+1):ℝ) = ((N+1).choose (k+1):ℝ)*(((N:ℝ)+1)-((k:ℝ)+1)) := by
        rw [← Nat.cast_succ, ← Nat.cast_succ, ← Nat.cast_sub hq]
        exact_mod_cast (Nat.mul_comm _ _).trans (Nat.choose_mul_succ_eq N (k+1))
      rw [e1,e2,weight,if_neg (by omega),Nat.cast_succ N,scale]
      rw [show N-k = (N-(k+1))+1 by omega, pow_succ b,show N+1-(k+1)-1=N-(k+1) by omega]
      simp only [Nat.cast_succ]
      dsimp [b,x]
      ring

private noncomputable def row (N j : ℕ) (f : ℕ → ℝ) :=
  ∑ q ∈ Finset.range (N+2), f q * (-1)^q * ((j+1).choose q:ℝ) * (q:ℝ)^j

private theorem transform (N : ℕ) (t : ℝ) (f : ℕ → ℝ) :
    (∑ q ∈ Finset.range (N+2), f q * weight (N+1) q (((N:ℝ)+1)*t)) =
    f 0 - ((N:ℝ)+1)*t*∑ j ∈ Finset.range (N+1), (N.choose j:ℝ)*(-t)^j*row N j f := by
  have hw : (∑ q ∈ Finset.range (N+2), f q * weight (N+1) q (((N:ℝ)+1)*t)) =
      ∑ q ∈ Finset.range (N+2), ((if q=0 then f q else 0) -
        f q*(((N:ℝ)+1)*t*(-1)^q*col N q (-(q:ℝ)*t))) := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [weight_column N q (Nat.le_of_lt_succ (Finset.mem_range.mp hq))]
    split_ifs <;> ring
  rw [hw,Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_range,Nat.zero_lt_succ,if_true]
  congr 1
  let term := fun q j : ℕ => f q*(((N:ℝ)+1)*t*(-1)^q)*
    ((N.choose j:ℝ)*((j+1).choose q:ℝ)*(-(q:ℝ)*t)^j)
  calc
    _ = ∑ q ∈ Finset.range (N+2), ∑ j ∈ Finset.range (N+1), term q j := by
      apply Finset.sum_congr rfl
      intro q _
      dsimp [term,col]
      rw [← Finset.mul_sum]
      ring
    _ = ∑ j ∈ Finset.range (N+1), ∑ q ∈ Finset.range (N+2), term q j := Finset.sum_comm
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [row,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      dsimp [term]
      rw [show -(q:ℝ)*t = (q:ℝ)*(-t) by ring,mul_pow]
      ring

private theorem row_short (N j : ℕ) (hj : j ≤ N) (f : ℕ → ℝ) :
    row N j f = ∑ q ∈ Finset.range (j+2), f q * (-1)^q * ((j+1).choose q:ℝ) * (q:ℝ)^j := by
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega : j+2 ≤ N+2))
  intro q hq ho
  rw [Finset.mem_range,not_lt] at ho
  simp [Nat.choose_eq_zero_of_lt (show j+1 < q by omega)]

private theorem row_unit (N j : ℕ) (hj : j ≤ N) : row N j (fun _ => 1) = 0 := by
  rw [row_short N j hj]
  have hz : ∑ q ∈ Finset.range (j+2), (-1:ℝ)^(j+1-q)*((j+1).choose q:ℝ)*(q:ℝ)^j = 0 := by
    exact_mod_cast alternating_vanish (j+1) j (by omega)
  rw [← mul_zero ((-1:ℝ)^(j+1)), ← hz, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have hq' := Finset.mem_range.mp hq
  have hsg : (-1:ℝ)^q = (-1)^(j+1)*(-1)^(j+1-q) := by
    rw [← pow_add, show j+1+(j+1-q) = q+2*(j+1-q) by omega,pow_add,pow_mul]; norm_num
  linear_combination (((j+1).choose q:ℝ)*(q:ℝ)^j)*hsg

private theorem row_sign (N j : ℕ) (hj : j ≤ N) :
    row N j (fun q => (-1)^q) = ∑ q ∈ Finset.range (j+2), ((j+1).choose q:ℝ)*(q:ℝ)^j := by
  rw [row_short N j hj]
  apply Finset.sum_congr rfl
  intro q _
  simp [← mul_pow]

theorem total_weight (r : ℕ) (hr : 0 < r) (s : ℝ) :
    ∑ q ∈ Finset.range (r+1), weight r q s = 1 := by
  obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  let t := s / ((N:ℝ)+1)
  have he : ((N:ℝ)+1)*t = s := by dsimp [t]; field_simp
  have h := transform N t (fun _ => 1)
  rw [he] at h
  have hz : (∑ j ∈ Finset.range (N+1), (N.choose j:ℝ)*(-t)^j*row N j (fun _ => 1))=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [row_unit N j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),mul_zero]
  simpa [hz] using h

theorem signed_weight (r : ℕ) (hr : 0 < r) (s : ℝ) :
    (∑ q ∈ Finset.range (r+1), (-1:ℝ)^q * weight r q s) = diagonalQ r s := by
  obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  let t := s/((N:ℝ)+1)
  have he : ((N:ℝ)+1)*t = s := by dsimp [t]; field_simp
  have H := transform N t (fun q => (-1)^q)
  rw [he] at H
  rw [H,diagonalQ]
  simp only [pow_zero,sub_eq_add_neg]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [row_sign N j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),R_sum]
  simp only [Nat.add_sub_cancel, Nat.cast_succ]
  have hc : ((N:ℝ)+1)*(N.choose j:ℝ) = ((N+1).choose (j+1):ℝ)*((j:ℝ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq N j
  change -(s * ((N.choose j:ℝ)*(-t)^j*_)) = _*_*_*t^(j+1)
  conv_lhs => rw [← he]
  rw [show -t = (-1)*t by ring, mul_pow, pow_succ t, pow_succ (-1:ℝ)]
  linear_combination -t*((-1:ℝ)^j*t^j)*(∑ q ∈ Finset.range (j+2), ((j+1).choose q:ℝ)*(q:ℝ)^j)*hc

private theorem parity_identity {r : ℕ} (hr : 0 < r) (s : ℝ) :
    diagonalQ r s = 1-2*oddMass r s := by
  rw [← signed_weight r hr s]
  conv_rhs => lhs; rw [← total_weight r hr s]
  rw [oddMass,Finset.sum_filter,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : q%2=1
  · rw [(Nat.odd_iff.mpr h).neg_one_pow,if_pos h]
    ring
  · have he : Even q := Nat.even_iff.mpr (by omega)
    simp [he.neg_one_pow,h]

theorem diagonal_bound_large (r : ℕ) (hr : 12 ≤ r) (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |diagonalQ r s - D s| ≤ 1 := by
  have R : 0 < r := by omega
  have wt (q : ℕ) (hq : q ∈ Finset.range (r+1)) := XuLarge.weight_pos
    (Nat.le_of_lt_succ (Finset.mem_range.mp hq)) h0 h1
  have ho : 0 ≤ oddMass r s := Finset.sum_nonneg (fun q hq => wt q (Finset.mem_filter.mp hq).1)
  have hsub : (Finset.range (r+1)).filter (fun q => q%2=1) ⊆ (Finset.range (r+1)).erase 0 := by
    intro q hq
    obtain ⟨hqr,hmod⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_erase.mpr ⟨by omega,hqr⟩
  have he := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q hq _ => wt q (Finset.mem_erase.mp hq).2)
  change oddMass r s ≤ _ at he
  have H := Finset.sum_erase_add (Finset.range (r+1)) (fun q => weight r q s) (Finset.mem_range.mpr (by omega : 0 < r+1))
  rw [total_weight r R s] at H
  have hw0 : weight r 0 s = 1-s := by simp [weight,Ne.symm R.ne']
  rw [hw0] at H
  have hpar := parity_identity R s
  exact xu_from_parity s _ _ h0 h1 (by linarith) (by linarith) (fun _ => by linarith)
    hpar (fun hs => XuLarge.odd_mass_large hr hs h1)

end XuWeights
