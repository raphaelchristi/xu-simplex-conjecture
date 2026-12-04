module

public import XuFaces
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Order.Compact

@[expose] public section

namespace XuExtrema
open TAMA.XuReduction
open scoped BigOperators
variable {d : ℕ}
private abbrev E (d : ℕ) := Fin d → ℝ

private def pair (y : E d) (i j : Fin d) (a b : ℝ) : E d :=
  fun k => if k = i then a else if k = j then b else y k

private theorem prod_replace (S : Finset (Fin d)) (i : Fin d) (a : ℝ) (y : E d) :
    S.prod (fun k => if k = i then a else y k) =
      (if i ∈ S then a else 1) * (S.erase i).prod y := by
  classical
  by_cases h : i ∈ S
  · rw [← S.mul_prod_erase (fun k => if k = i then a else y k) h, if_pos h, if_pos rfl]
    congr 1
    exact Finset.prod_congr rfl fun k hk => if_neg (Finset.mem_erase.mp hk).1
  · simp only [if_neg h, Finset.erase_eq_of_notMem h, one_mul]
    exact Finset.prod_congr rfl fun k hk => if_neg (fun (e : k = i) => h (e ▸ hk))

private theorem sum_replace (S : Finset (Fin d)) (i : Fin d) (a : ℝ) (y : E d) :
    S.sum (fun k => if k = i then a else y k) =
      (if i ∈ S then a else 0) + (S.erase i).sum y := by
  classical
  by_cases h : i ∈ S
  · rw [← S.add_sum_erase (fun k => if k = i then a else y k) h, if_pos h, if_pos rfl]
    congr 1
    exact Finset.sum_congr rfl fun k hk => if_neg (Finset.mem_erase.mp hk).1
  · simp only [if_neg h, Finset.erase_eq_of_notMem h, zero_add]
    exact Finset.sum_congr rfl fun k hk => if_neg (fun (e : k = i) => h (e ▸ hk))

private theorem mass_pair (y : E d) {i j : Fin d} (hne : i ≠ j) (a b : ℝ) :
    ∑ k, pair y i j a b k = a + b + ((Finset.univ.erase i).erase j).sum y := by
  simp only [pair, sum_replace, Finset.mem_univ, Finset.mem_erase, and_true,
    if_true, if_pos (Ne.symm hne)]
  ring

private theorem elementary_one (y : E d) : elementary y 1 = ∑ k, y k := by
  simp [elementary, Finset.powersetCard_one]

/-- A linear identity on the five configurations obtained by redistributing two coordinates. -/
private def trace (y : E d) (i j : Fin d) (u v : ℝ) (f : E d → ℝ) : Prop :=
  let p := pair y i j
  let m := u+v
  m^2 * (f (p u v) + f (p v u)) =
    8*u*v*f (p (m/2) (m/2)) + (u-v)^2 * (f (p m 0) + f (p 0 m))

private theorem elementary_trace (y : E d) (i j : Fin d) (u v : ℝ) (n : ℕ) :
    trace y i j u v (fun x => elementary x n) := by
  classical
  unfold elementary
  let B := (Finset.univ : Finset (Fin d)).powersetCard n
  change trace y i j u v (fun x => ∑ S ∈ B, S.prod x)
  induction B using Finset.induction_on with
  | empty => simp [trace]
  | @insert S B h ih =>
    have mono : trace y i j u v (fun x => S.prod x) := by
      unfold trace pair
      simp only [prod_replace]
      split_ifs <;> ring
    unfold trace at ih mono ⊢
    simp only [Finset.sum_insert h]
    linear_combination mono + ih

private theorem xu_trace (y : E d) {i j : Fin d} (hne : i ≠ j) (u v : ℝ) (n : ℕ) :
    trace y i j u v (fun x => originalT x n) := by
  induction n with
  | zero =>
    have h3 := elementary_trace y i j u v 3
    have h2 := elementary_trace y i j u v 2
    unfold trace at *
    simp only [originalT, elementary_one, mass_pair _ hne]
    linear_combination 72 * h3 - 8 * h2
  | succ k ih =>
    have he := elementary_trace y i j u v (k+4)
    unfold trace at *
    simp only [originalT]
    linear_combination (paperR (k+4) : ℝ) * he - ih

private theorem perm_eq (p : Equiv.Perm (Fin d)) (y : E d) (n : ℕ) :
    originalT (y ∘ p) n = originalT y n := by
  have he (j : ℕ) : elementary (y ∘ p) j = elementary y j := by
    unfold elementary
    apply Finset.sum_equiv p.finsetCongr
    · intro S
      simp
    · intro S _
      simp [Function.comp_def]
  induction n with
  | zero => simp only [originalT, he]
  | succ k ih => simp only [originalT, he, ih]

private theorem swap_pair (y : E d) {i j : Fin d} (hne : i ≠ j) (u v : ℝ) :
    pair y i j u v ∘ Equiv.swap i j = pair y i j v u := by
  funext k
  by_cases hi : k = i
  · subst k
    simp [pair, Function.comp_def, hne.symm]
  by_cases hj : k = j
  · subst k
    simp [pair, Function.comp_def, hne.symm]
  simp [Function.comp_def, Equiv.swap_apply_of_ne_of_ne hi hj, pair, hi, hj]

private theorem transfer (y : E d) {i j : Fin d} (hne : i ≠ j) (u v : ℝ) (n : ℕ) :
    (u+v)^2 * originalT (pair y i j u v) n =
    4*u*v * originalT (pair y i j ((u+v)/2) ((u+v)/2)) n +
    (u-v)^2 * originalT (pair y i j 0 (u+v)) n := by
  have hs (a b : ℝ) : originalT (pair y i j b a) n = originalT (pair y i j a b) n := by
    rw [← swap_pair y hne a b, perm_eq]
  have h := xu_trace y hne u v n
  unfold trace at h
  dsimp only at h
  rw [hs u v, hs 0 (u+v)] at h
  linear_combination h / 2

/-- Indices of the nonzero coordinates. -/
noncomputable def support (x : Fin d → ℝ) : Finset (Fin d) :=
  Finset.univ.filter (fun i => x i ≠ 0)

@[simp] private theorem mem_support {x : E d} {i : Fin d} :
    i ∈ support x ↔ x i ≠ 0 := by simp [support]

private def slice (A : Finset (Fin d)) (s : ℝ) : Set (E d) :=
  Set.Icc (fun _ => 0) (fun k => if k ∈ A then 1 else 0) ∩ {y | ∑ k, y k = s}

private theorem compact_slice (A : Finset (Fin d)) (s : ℝ) : IsCompact (slice A s) :=
  isCompact_Icc.inter_right (isClosed_eq (continuous_finset_sum _ fun k _ => continuous_apply k)
    continuous_const)

private theorem mem_slice {A : Finset (Fin d)} {y : E d} {s : ℝ} (hs : s ≤ 1) :
    y ∈ slice A s ↔ (∀ k, 0 ≤ y k) ∧ support y ⊆ A ∧ ∑ k, y k = s := by
  classical
  constructor
  · rintro ⟨⟨h0, h1⟩, hsum⟩
    refine ⟨h0, ?_, hsum⟩
    intro k hk
    by_contra h
    have hle := h1 k
    simp only [if_neg h] at hle
    exact (mem_support.mp hk) (le_antisymm hle (h0 k))
  · rintro ⟨h0, hA, hsum⟩
    refine ⟨⟨h0, ?_⟩, hsum⟩
    intro k
    change y k ≤ (if k ∈ A then 1 else 0)
    by_cases hk : k ∈ A
    · rw [if_pos hk]
      exact (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ k)).trans (hsum.le.trans hs)
    · rw [if_neg hk]
      by_contra! h
      exact hk (hA (mem_support.mpr h.ne'))

private theorem continuous_xu (n : ℕ) : Continuous (fun y : E d => originalT y n) := by
  have he (j : ℕ) : Continuous (fun y : E d => elementary y j) :=
    continuous_finset_sum _ fun S _ => continuous_finset_prod _ fun k _ => continuous_apply k
  induction n with
  | zero =>
    exact (((((continuous_const.mul (he 3)).sub (continuous_const.mul (he 1))).add
      (continuous_const.mul ((he 1).pow 2))).sub (continuous_const.mul (he 2))).add continuous_const)
  | succ k ih => exact (continuous_const.mul (he (k+4))).sub ih

private theorem pair_self (y : E d) (i j : Fin d) : pair y i j (y i) (y j) = y := by
  funext k
  simp only [pair]
  split_ifs <;> simp_all

private theorem transfer_mem {y : E d} {A : Finset (Fin d)} {s : ℝ}
    (hs : s ≤ 1) (hy : y ∈ slice A s) {i j : Fin d} (hi : i ∈ support y)
    (hj : j ∈ support y) (hne : i ≠ j) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b = y i+y j) : pair y i j a b ∈ slice A s := by
  obtain ⟨h0, hA, hsum⟩ := (mem_slice hs).mp hy
  apply (mem_slice hs).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro k
    simp only [pair]
    split_ifs <;> first | assumption | exact h0 k
  · intro k hk
    by_cases hki : k = i
    · exact hki ▸ hA hi
    by_cases hkj : k = j
    · exact hkj ▸ hA hj
    apply hA
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [pair, hki, hkj] using (Finset.mem_filter.mp hk).2⟩
  · rw [mass_pair _ hne, hab, ← mass_pair _ hne, pair_self, hsum]

private theorem merged_smaller (y : E d) {i j : Fin d}
    (hi : i ∈ support y) (hj : j ∈ support y) :
    (support (pair y i j 0 (y i+y j))).card < (support y).card := by
  classical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro k hk
    by_cases hki : k = i
    · exact hki ▸ hi
    by_cases hkj : k = j
    · exact hkj ▸ hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [pair, hki, hkj] using (Finset.mem_filter.mp hk).2⟩
  · intro he
    have : i ∈ support (pair y i j 0 (y i+y j)) := he ▸ hi
    simp [support, pair] at this

/-- A signed maximum on a fixed-mass simplex slice has a representative
whose nonzero coordinates are equal, supported on the original allowed indices. -/
private theorem equal_max (x : E d) (hx : Simplex x) (n : ℕ) (c : ℝ) :
    ∃ y ∈ slice (support x) (∑ k, x k),
      c * originalT x n ≤ c * originalT y n ∧
      ∀ i ∈ support y, ∀ j ∈ support y, y i = y j := by
  classical
  let K := slice (support x) (∑ k, x k)
  let f := fun y : E d => c * originalT y n
  have hxin : x ∈ K := (mem_slice hx.2).mpr ⟨hx.1, fun _ h => h, rfl⟩
  obtain ⟨w, hw, hmax⟩ := (compact_slice _ _).exists_isMaxOn ⟨x,hxin⟩
    ((continuous_const.mul (continuous_xu n)).continuousOn (f := f))
  let P := fun k : ℕ => ∃ y ∈ K, f y = f w ∧ (support y).card = k
  have hex : ∃ k, P k := ⟨_,w,hw,rfl,rfl⟩
  obtain ⟨y,hy,hyw,hycount⟩ := Nat.find_spec hex
  have H (z : E d) (hz : z ∈ K) : f z ≤ f y := hyw ▸ isMaxOn_iff.mp hmax z hz
  refine ⟨y,hy,H x hxin,?_⟩
  intro i hi j hj
  by_contra hdiff
  have hij : i ≠ j := fun hij => hdiff (congrArg y hij)
  have h0 := ((mem_slice hx.2).mp hy).1
  have hu := lt_of_le_of_ne (h0 i) (Ne.symm (mem_support.mp hi))
  have hv := lt_of_le_of_ne (h0 j) (Ne.symm (mem_support.mp hj))
  let m := y i + y j
  let mid := pair y i j (m/2) (m/2)
  let endpt := pair y i j 0 m
  have hm : 0 < m := add_pos hu hv
  have hmid : mid ∈ K := transfer_mem hx.2 hy hi hj hij (by positivity) (by positivity)
    (by dsimp [m]; ring)
  have hend : endpt ∈ K := transfer_mem hx.2 hy hi hj hij le_rfl hm.le (zero_add _)
  have ht := transfer y hij (y i) (y j) n
  rw [pair_self] at ht
  have hbal : m^2 * f y = 4*y i*y j*f mid + (y i-y j)^2*f endpt := by
    dsimp [m,f,mid,endpt]
    linear_combination c*ht
  have heq : f endpt = f y := by
    apply le_antisymm (H endpt hend)
    by_contra! hlt
    have ha := mul_le_mul_of_nonneg_left (H mid hmid) (show 0 ≤ 4*y i*y j by positivity)
    have hb := mul_lt_mul_of_pos_left hlt (sq_pos_of_ne_zero (sub_ne_zero.mpr hdiff))
    dsimp [m] at hbal
    linarith only [hbal, show 4*y i*y j*f mid + (y i-y j)^2*f endpt <
      (y i+y j)^2*f y from (add_lt_add_of_le_of_lt ha hb).trans_eq (by ring)]
  have hmin := Nat.find_min' hex (show P (support endpt).card from ⟨endpt,hend,heq.trans hyw,rfl⟩)
  have hlt := merged_smaller y hi hj
  exact (not_lt_of_ge (hycount.trans_le hmin)) hlt

/-- Equal positive coordinates are uniquely determined by their sum and their indices. -/
private theorem equal_coordinates (y : E d) (s : ℝ) (hs : ∑ k, y k = s)
    (he : ∀ i ∈ support y, ∀ j ∈ support y, y i = y j) :
    y = fun k => if k ∈ support y then s / (support y).card else 0 := by
  classical
  funext i
  by_cases hi : i ∈ support y
  · rw [if_pos hi]
    have hcard : (0 : ℝ) < (support y).card := by
      exact_mod_cast Finset.card_pos.mpr (show (support y).Nonempty from ⟨i,hi⟩)
    apply (eq_div_iff hcard.ne').mpr
    calc
      y i * (support y).card = ∑ k ∈ support y, y i := by simp [nsmul_eq_mul, mul_comm]
      _ = ∑ k, (if k ∈ support y then y i else 0) := (Fintype.sum_ite_mem _ (fun _ => y i)).symm
      _ = ∑ k, y k := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : k ∈ support y
        · simpa [hk] using he i hi k hk
        · simpa [hk] using (not_ne_iff.mp (fun h => hk (mem_support.mpr h))).symm
      _ = s := hs
  · simp only [if_neg hi]
    exact not_ne_iff.mp fun h => hi (mem_support.mpr h)

/-- Dimension-free reduction for Xu's original recurrence, preserving mass and
allowing only previously active indices. The degree index is arbitrary. -/
theorem reduce_to_equal_coordinates (x : Fin d → ℝ) (hx : Simplex x) (n : ℕ) :
    ∃ S ⊆ support x, |originalT x n| ≤
      |originalT (fun k => if k ∈ S then (∑ j, x j) / (S.card : ℝ) else 0) n| := by
  classical
  let c : ℝ := if 0 ≤ originalT x n then 1 else -1
  obtain ⟨y,hy,hval,hconst⟩ := equal_max x hx n c
  obtain ⟨_, hsub, hsum⟩ := (mem_slice hx.2).mp hy
  refine ⟨support y,hsub,?_⟩
  conv_rhs => rw [← equal_coordinates y _ hsum hconst]
  by_cases h : 0 ≤ originalT x n
  · simpa [c,h,abs_of_nonneg h] using (show originalT x n ≤ |originalT y n| from
      (by simpa [c,h] using hval : originalT x n ≤ originalT y n).trans (le_abs_self _))
  · rw [abs_of_neg (lt_of_not_ge h)]
    exact (by simpa [c,h] using hval : -originalT x n ≤ -originalT y n).trans (neg_le_abs _)

private theorem equal_point_simplex (S : Finset (Fin d)) (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    Simplex (fun i => if i ∈ S then s / (S.card : ℝ) else 0) := by
  classical
  refine ⟨fun i => by dsimp only; split_ifs <;> positivity, ?_⟩
  rw [Fintype.sum_ite_mem S (fun _ => s / (S.card : ℝ))]
  by_cases h : S.card = 0
  · simp [h]
  · have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast h
    simpa [nsmul_eq_mul, mul_div_cancel₀, hc, mul_comm] using h1

/-- An exact criterion for every uniform absolute bound, in any fixed dimension. -/
theorem bound_iff_equal_coordinates (d n : ℕ) (B : ℝ) :
    (∀ x : Fin d → ℝ, Simplex x → |originalT x n| ≤ B) ↔
    ∀ (S : Finset (Fin d)) (s : ℝ), 0 ≤ s → s ≤ 1 →
      |originalT (fun i => if i ∈ S then s / (S.card : ℝ) else 0) n| ≤ B := by
  constructor
  · intro h S s h0 h1
    exact h _ (equal_point_simplex S s h0 h1)
  · intro h x hx
    obtain ⟨S,_,hle⟩ := reduce_to_equal_coordinates x hx n
    exact hle.trans (h S _ (Finset.sum_nonneg fun i _ => hx.1 i) hx.2)

/-- In arbitrary ambient dimension, arbitrary masses on up to eleven coordinates. -/
theorem conjecture44_support_le_eleven {d : ℕ} (hd : 6 ≤ d) (x : Fin d → ℝ)
    (hx : Simplex x) (hs : (support x).card ≤ 11) : |originalT x (d-3)| ≤ 1 := by
  obtain ⟨S,hS,hle⟩ := reduce_to_equal_coordinates x hx (d-3)
  exact hle.trans (XuFaces.xu_bound_on_face_rays hd S ((Finset.card_le_card hS).trans hs)
    _ (Finset.sum_nonneg fun i _ => hx.1 i) hx.2)

/-- All real points of the closed simplex in dimensions six through eleven. -/
theorem conjecture44_six_to_eleven {d : ℕ} (hd : 6 ≤ d) (hu : d ≤ 11)
    (x : Fin d → ℝ) (hx : Simplex x) : |originalT x (d-3)| ≤ 1 := by
  apply conjecture44_support_le_eleven hd x hx
  exact (show (support x).card ≤ d by simpa using (support x).card_le_univ).trans hu

end XuExtrema
