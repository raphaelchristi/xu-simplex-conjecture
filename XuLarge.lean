module

public import XuReduction
public import XuSimplified
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace XuLarge
open TAMA.XuReduction
open scoped BigOperators
open Real Set
set_option maxHeartbeats 1200000

private theorem increasing_between {f f' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hd : ∀ x ∈ Icc 0 b, HasDerivAt f (f' x) x)
    (hn : ∀ x ∈ Icc 0 b, 0 ≤ f' x) : f 0 ≤ f b := by
  have H := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 b)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => hn x (interior_subset hx))
  exact H ⟨le_rfl,hb⟩ ⟨hb,le_rfl⟩ hb

private theorem log_plus {v : ℝ} (hv : 0 ≤ v) : v - v^2/2 ≤ log (1+v) := by
  let f := fun x : ℝ => log (1+x) - x + x^2/2
  let g := fun x : ℝ => (1+x)⁻¹ - 1 + x
  have hd (x : ℝ) (hx : x ∈ Icc 0 v) : HasDerivAt f (g x) x := by
    have hh := (((hasDerivAt_id x).const_add 1).log (by dsimp; linarith [hx.1])).sub (hasDerivAt_id x)
    convert hh.add (((hasDerivAt_id x).pow 2).div_const 2) using 1
    all_goals simp [f, g, Pi.add_def, Pi.sub_def, div_eq_mul_inv, id_def] <;> first | (apply funext; intro y; ring) | ring
  have hn (x : ℝ) (hx : x ∈ Icc 0 v) : 0 ≤ g x := by
    dsimp [g]
    have hp : 0 < 1+x := by linarith [hx.1]
    apply nonneg_of_mul_nonneg_left (b := 1+x) _ hp
    field_simp
    nlinarith [sq_nonneg x]
  have H := increasing_between hv hd hn
  simp [f] at H
  linarith

private theorem log_minus {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/3) :
    -a-3/4*a^2 ≤ log (1-a) := by
  let f := fun x : ℝ => log (1-x) + x + 3/4*x^2
  let g := fun x : ℝ => -(1-x)⁻¹ + 1 + 3/2*x
  have hd (x : ℝ) (hx : x ∈ Icc 0 a) : HasDerivAt f (g x) x := by
    have hh := (((hasDerivAt_id x).const_sub 1).log (by dsimp; linarith [hx.2])).add (hasDerivAt_id x)
    convert hh.add (((hasDerivAt_id x).pow 2).const_mul (3/4)) using 1
    all_goals simp [f, g, Pi.add_def, Pi.sub_def, div_eq_mul_inv, id_def] <;> first | (apply funext; intro y; ring) | ring
  have hn (x : ℝ) (hx : x ∈ Icc 0 a) : 0 ≤ g x := by
    dsimp [g]
    have hp : 0 < 1-x := by linarith [hx.2]
    apply nonneg_of_mul_nonneg_left (b := 1-x) _ hp
    rw [show (-(1-x)⁻¹ + 1 + 3/2*x)*(1-x) = x*(1-3*x)/2 by field_simp <;> ring]
    nlinarith [mul_nonneg hx.1 (show 0 ≤ 1-3*x by linarith [hx.2])]
  have H := increasing_between ha hd hn
  simp [f] at H
  linarith

private theorem bernoulli_ratio (m : ℕ) (hm : 0 < m) :
    (4/11 : ℝ) * ((m:ℝ)+1)^m ≤ (m:ℝ)^m := by
  have h : (0:ℝ) < m := by exact_mod_cast hm
  have hb := pow_le_pow_left₀ (by positivity : 0 ≤ 1+(m:ℝ)⁻¹)
    (show 1+(m:ℝ)⁻¹ ≤ exp ((m:ℝ)⁻¹) by simpa [add_comm] using add_one_le_exp ((m:ℝ)⁻¹)) m
  rw [← exp_nat_mul, mul_inv_cancel₀ h.ne'] at hb
  have hh : (1+(m:ℝ)⁻¹)^m ≤ 11/4 := hb.trans (exp_one_lt_d9.le.trans (by norm_num))
  have he : (m:ℝ)+1 = (1+(m:ℝ)⁻¹)*m := by field_simp
  rw [he, mul_pow]
  calc
    _ = ((4/11:ℝ)*(1+(m:ℝ)⁻¹)^m)*(m:ℝ)^m := by ring
    _ ≤ 1*(m:ℝ)^m := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := one_mul _

private theorem baseline (n q : ℕ) (hn : 0 < n) :
    (4/11 : ℝ)^q * ((n+q:ℕ):ℝ)^(n+q) ≤
    ((n+1).ascFactorial q:ℝ) * (n:ℝ)^n := by
  induction q with
  | zero => simp
  | succ q ih =>
    let m := n+q
    have hr := bernoulli_ratio m (by dsimp [m]; omega)
    have hstep := mul_le_mul_of_nonneg_left hr (show 0 ≤ (4/11:ℝ)^q by positivity)
    have hmul := mul_le_mul_of_nonneg_right (hstep.trans ih) (show (0:ℝ) ≤ (m:ℝ)+1 by positivity)
    rw [Nat.ascFactorial_succ, Nat.cast_mul, show n+(q+1) = m+1 by omega, Nat.cast_add, Nat.cast_one,
      pow_succ ((m:ℝ)+1), pow_succ (4/11:ℝ)]
    have he : ((n+1+q:ℕ):ℝ) = (m:ℝ)+1 := by dsimp [m]; push_cast; ring
    rw [he]
    linarith only [hmul]

private theorem decay (q n : ℕ) (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/3) :
    1 - (3*(q:ℝ)/4+(q:ℝ)^2/(2*n))*a^2 ≤
      (1-a)^q * (1+(q:ℝ)*a/n)^n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs : 0 < 1-a := by linarith
  have hv : 0 ≤ (q:ℝ)*a/n := by positivity
  have hs' : 0 < 1+(q:ℝ)*a/n := by linarith
  have h1 := mul_le_mul_of_nonneg_left (log_minus ha ha') (Nat.cast_nonneg (α := ℝ) q)
  have h2 := mul_le_mul_of_nonneg_left (log_plus hv) hn'.le
  let z := (3*(q:ℝ)/4+(q:ℝ)^2/(2*n))*a^2
  have hz : -z ≤ log ((1-a)^q * (1+(q:ℝ)*a/n)^n) := by
    rw [log_mul (pow_ne_zero _ hs.ne') (pow_ne_zero _ hs'.ne'), log_pow, log_pow]
    refine le_trans (b := (q:ℝ)*(-a-3/4*a^2)+(n:ℝ)*((q:ℝ)*a/n-((q:ℝ)*a/n)^2/2)) ?_ (add_le_add h1 h2)
    apply le_of_eq
    dsimp [z]
    field_simp
    ring
  have h := exp_le_exp.mpr hz
  rw [exp_log (mul_pos (pow_pos hs _) (pow_pos hs' _))] at h
  exact (by simpa [sub_eq_add_neg,add_comm] using add_one_le_exp (-z) : 1-z ≤ exp (-z)).trans h

private noncomputable def L (q : ℕ) : ℝ := (4/11:ℝ)^q * (q:ℝ)^q / (q.factorial:ℝ)
private noncomputable def K (q : ℕ) : ℝ := 3*(q:ℝ)/4 + (q:ℝ)^2/(2*(12-(q:ℝ)))

private theorem majorant (n q : ℕ) (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    L q * (s^q * (1+(q:ℝ)*(1-s)/n)^n) ≤
      ((n+q).choose q:ℝ)*((q:ℝ)*s/(n+q))^q*(1-(q:ℝ)*s/(n+q))^(n-1) := by
  have N : (0:ℝ) < n := by exact_mod_cast hn
  have R : 0 < (n:ℝ)+q := by positivity
  have F : (0:ℝ) < q.factorial := by exact_mod_cast q.factorial_pos
  let v := 1+(q:ℝ)*(1-s)/n
  let b := 1-(q:ℝ)*s/((n:ℝ)+q)
  have hbase : b = (n:ℝ)*v/((n:ℝ)+q) := by dsimp [b,v]; field_simp; ring
  have hv : 0 ≤ v := by have hh := sub_nonneg.mpr hs1; dsimp [v]; positivity
  have hb : 0 ≤ b := by rw [hbase]; positivity
  have hb1 : b ≤ 1 := by dsimp [b]; linarith [show 0 ≤ (q:ℝ)*s/((n:ℝ)+q) by positivity]
  have H := baseline n q hn
  push_cast at H
  have hc : (4/11:ℝ)^q ≤ ((n+1).ascFactorial q:ℝ)*(n:ℝ)^n/((n:ℝ)+q)^(n+q) :=
    (le_div_iff₀ (pow_pos R _)).mpr H
  change L q * (s^q * v^n) ≤ _ * _ * b^(n-1)
  calc
    _ = (4/11:ℝ)^q * ((q:ℝ)^q / q.factorial * (s^q*v^n)) := by unfold L; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (show 0 ≤ (q:ℝ)^q / q.factorial * (s^q*v^n) by positivity)
    _ = ((n+q).choose q:ℝ)*((q:ℝ)*s/(n+q))^q*b^n := by
      rw [hbase, Nat.ascFactorial_eq_factorial_mul_choose, Nat.cast_mul, pow_add]
      simp only [mul_pow, div_pow]
      field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb hb1 (Nat.sub_le _ _)) (by positivity)

private theorem weight_lower {r q : ℕ} (hr : 12 ≤ r) (hq : q < 12) {s : ℝ}
    (hs : 2/3 ≤ s) (hs1 : s ≤ 1) :
    (1-s)*(L q*(1-K q*(1-s)^2)) ≤ weight r q s := by
  let n := r-q
  have hn : 0 < n := by omega
  have he : r = n+q := by omega
  have N : (0:ℝ) < n := by exact_mod_cast hn
  have Q : (q:ℝ) < 12 := by exact_mod_cast hq
  have D : 12-(q:ℝ) ≤ n := by
    have h : (12:ℝ) ≤ (n:ℝ)+q := by exact_mod_cast (show 12 ≤ n+q by omega)
    linarith
  have hker : 3*(q:ℝ)/4 + (q:ℝ)^2/(2*n) ≤ K q := by
    unfold K
    apply add_le_add_right
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
  have ha := decay q n hn (sub_nonneg.mpr hs1) (show 1-s ≤ 1/3 by linarith)
  have ha' : 1-K q*(1-s)^2 ≤ s^q*(1+(q:ℝ)*(1-s)/n)^n := by
    rw [show 1-(1-s) = s by ring] at ha
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hker (sq_nonneg _)) 1).trans ha
  have hl : 0 ≤ L q := by unfold L; positivity
  have h := (mul_le_mul_of_nonneg_left ha' hl).trans (majorant n q hn (by linarith) hs1)
  have hw := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hs1)
  rw [weight, if_neg (by omega : q ≠ r), he]
  simpa only [Nat.add_sub_cancel, Nat.cast_add, mul_assoc, mul_left_comm, mul_comm] using hw

theorem weight_pos {r q : ℕ} (hq : q ≤ r) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    0 ≤ weight r q s := by
  unfold weight
  split_ifs with he
  · positivity
  · have hr : 0 < r := by omega
    have hr' : (0:ℝ) < r := by exact_mod_cast hr
    have hq' : (q:ℝ) ≤ r := by exact_mod_cast hq
    have hb : (q:ℝ)*s/(r:ℝ) ≤ 1 := (div_le_one hr').mpr ((mul_le_of_le_one_right (by positivity) h1).trans hq')
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h1)) (by positivity))
      (pow_nonneg (sub_nonneg.mpr hb) _)

private theorem five_terms {r : ℕ} (hr : 12 ≤ r) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    weight r 1 s + weight r 3 s + weight r 5 s + weight r 7 s + weight r 9 s ≤ oddMass r s := by
  let J : Finset ℕ := {1,3,5,7,9}
  have hsub : J ⊆ (Finset.range (r+1)).filter (fun q => q % 2 = 1) := by
    intro q hq
    simp only [J, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> simp [Finset.mem_filter] <;> omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i hi _ => weight_pos (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)) h0 h1)
  simpa [J,oddMass,add_assoc] using hle

private theorem upper_slice {r : ℕ} (hr : 12 ≤ r) {s : ℝ} (h0 : 2/3 ≤ s) (h1 : s < 1) :
    (1-s)*(2*s-1) ≤ oddMass r s := by
  let a := 1-s
  have ha : 0 < a := sub_pos.mpr h1
  have hb : a ≤ 1/3 := by dsimp [a]; linarith
  have weight_ratio (q : ℕ) (hq : q < 12) : L q*(1-K q*a^2) ≤ weight r q s/a := by
    apply (le_div_iff₀ ha).mpr
    simpa [a,mul_comm] using weight_lower hr hq h0 h1.le
  have h := five_terms hr (by linarith : 0 ≤ s) h1.le
  have ha' := div_le_div_of_nonneg_right h ha.le
  simp only [add_div] at ha'
  have h5 := add_le_add (add_le_add (add_le_add (add_le_add (weight_ratio 1 (by decide))
    (weight_ratio 3 (by decide))) (weight_ratio 5 (by decide))) (weight_ratio 7 (by decide))) (weight_ratio 9 (by decide))
  have major := h5.trans ha'
  norm_num [L,K,Nat.factorial] at major
  have hfin := XuSimplified.parity_from_five_terms a (oddMass r s/a) ha.le hb (by linarith only [major])
  have hmul := (le_div_iff₀ ha).mp hfin
  dsimp [a] at hmul
  linarith only [hmul]

private theorem exp_two_thirds : exp (2/3) ≤ 2 := by
  have h : exp (2/3) ^ 3 = exp 1 ^ 2 := by
    rw [← exp_nat_mul, ← exp_nat_mul]
    norm_num
  have e : exp 1 ≤ 11/4 := exp_one_lt_d9.le.trans (by norm_num)
  have h2 := pow_le_pow_left₀ (exp_pos 1).le e 2
  by_contra! H
  have hu := pow_lt_pow_left₀ H (by norm_num : (0:ℝ) ≤ 2) (by decide : 3 ≠ 0)
  linarith only [hu,h,h2]

private theorem lower_slice {r : ℕ} (hr : 12 ≤ r) {s : ℝ} (h0 : 1/2 ≤ s) (h1 : s ≤ 2/3) :
    (1-s)*(2*s-1) ≤ oddMass r s := by
  have R : (12:ℝ) ≤ r := by exact_mod_cast hr
  have Rp : (0:ℝ) < r := by linarith
  have hs : 0 ≤ s := by linarith
  let b := 1-s/(r:ℝ)
  have B : 0 < b := by dsimp [b]; have := (div_lt_one Rp).mpr (show s < (r:ℝ) by linarith); linarith
  have he : 1-b⁻¹ = -s/((r:ℝ)-s) := by
    have hh : (r:ℝ)-s ≠ 0 := by linarith
    dsimp [b]; field_simp [hh] <;> ring
  have hh := one_sub_inv_le_log_of_pos B
  rw [he] at hh
  have hr2 : ((r-2:ℕ):ℝ) = (r:ℝ)-2 := by rw [Nat.cast_sub (by omega : 2 ≤ r)]; norm_num
  have hlog : -s ≤ log (b^(r-2)) := by
    rw [log_pow,hr2]
    refine le_trans (b := ((r:ℝ)-2)*(-s/((r:ℝ)-s))) ?_ (mul_le_mul_of_nonneg_left hh (by linarith))
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by linarith)).mpr
    nlinarith [mul_nonneg hs (show 0 ≤ 2-s by linarith)]
  have hl : (1/2:ℝ) ≤ b^(r-2) := by
    have h := exp_le_exp.mpr hlog
    rw [exp_log (pow_pos B _),exp_neg] at h
    apply le_trans _ h
    rw [← one_div, le_div_iff₀ (exp_pos _)]
    linarith [((exp_le_exp.mpr h1).trans exp_two_thirds)]
  have H := mul_le_mul_of_nonneg_left hl hs
  have w : (1-s)*(2*s-1) ≤ weight r 1 s := by
    rw [weight,if_neg (by omega : 1 ≠ r),Nat.choose_one_right,Nat.cast_one,one_mul,pow_one,
      show r-1-1 = r-2 by omega]
    change _ ≤ _ * _ * _ * b^(r-2)
    rw [show (r:ℝ)*(1-s)*(s/(r:ℝ)) = (1-s)*s by field_simp <;> ring]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [H,h1]) (by linarith)
  apply w.trans
  unfold oddMass
  apply Finset.single_le_sum (f := fun q => weight r q s)
  · intro q hq
    exact weight_pos (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hq).1)) hs (by linarith)
  · simp
    omega

/-- Uniform lower bound on odd mass for every support size at least twelve. -/
theorem odd_mass_large {r : ℕ} (hr : 12 ≤ r) {s : ℝ} (h0 : 1/2 ≤ s) (h1 : s ≤ 1) :
    (1-s)*(2*s-1) ≤ oddMass r s := by
  rcases eq_or_lt_of_le h1 with rfl|hs
  · simp only [sub_self, zero_mul]
    exact Finset.sum_nonneg fun q hq => weight_pos
      (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hq).1)) zero_le_one le_rfl
  · by_cases h : s ≤ 2/3
    · exact lower_slice hr h0 h
    · exact upper_slice hr (le_of_not_ge h) hs

end XuLarge
