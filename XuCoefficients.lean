module

public import XuReduction
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace XuCoefficients
open TAMA.XuReduction
open scoped BigOperators

theorem list_range_sum {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

private theorem diff_pow (n j : ℕ) (h : j < n) :
    (fwdDiff (1:ℤ))^[n] (fun x : ℤ => x^j) = 0 := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    have hd : fwdDiff (1:ℤ) (fun x : ℤ => x^j) =
        ∑ i ∈ Finset.range j, (j.choose i : ℤ) • (fun x : ℤ => x^i) := by
      funext x
      simp [fwdDiff,add_pow,Finset.sum_range_succ,Finset.sum_apply,zsmul_eq_mul,mul_comm]
    rw [Function.iterate_succ_apply, hd, fwdDiff_iter_finset_sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [fwdDiff_iter_const_smul, ih i (by have := Finset.mem_range.mp hi; omega), smul_zero]

theorem alternating_vanish (n j : ℕ) (h : j < n) :
    ∑ k ∈ Finset.range (n+1), (-1:ℤ)^(n-k)*(n.choose k:ℤ)*(k:ℤ)^j = 0 := by
  have H := congrFun (diff_pow n j h) 0
  rw [fwdDiff_iter_eq_sum_shift] at H
  simpa [zsmul_eq_mul] using H

theorem R_sum (n : ℕ) : (R n : ℝ) = n * ∑ k ∈ Finset.range (n+1),
    (n.choose k : ℝ)*(k:ℝ)^(n-1) := by simp [R,list_range_sum]

/-- The finite-difference proof for the published constants. The cancellation
also appears in caa1982's 2026 proof of OEIS A210627 (open-math-agents PR 23520). -/
theorem paperR_eq (d : ℕ) (hd : 4 ≤ d) : paperR d = (R d : ℤ) := by
  obtain ⟨m,rfl⟩ : ∃ m, d=m+4 := ⟨d-4,by omega⟩
  let n := m+4
  let g := fun (k : ℕ) => (k:ℤ)^(n-3) * (n.choose k:ℤ) *
      ((-1)^k * (9*(k:ℤ)^2-32*k+24) + (k:ℤ)^2)
  have hz : (((List.range (n+1)).take 4).map g).sum = 0 := by
    rw [List.take_range,min_eq_left (by omega)]
    simp [List.range_succ,g,n,show m+4-3=m+1 by omega,pow_succ]
  have hsplit := congrArg (fun l : List ℕ => (l.map g).sum) (List.take_append_drop 4 (List.range (n+1)))
  simp only [List.map_append,List.sum_append,hz,zero_add,list_range_sum] at hsplit
  rw [paperR,if_neg (by omega),R,list_range_sum]
  push_cast
  apply congrArg ((n:ℤ)*·)
  change (((List.range (n+1)).drop 4).map g).sum = _
  rw [hsplit]
  have sgn (k : ℕ) (hk : k ∈ Finset.range (n+1)) : (-1:ℤ)^k = (-1)^n*(-1)^(n-k) := by
    rw [← pow_add, show n+(n-k)=k+2*(n-k) by have := Finset.mem_range.mp hk; omega, pow_add,pow_mul]
    norm_num
  let alt := fun j => ∑ k ∈ Finset.range (n+1), (-1:ℤ)^(n-k)*(n.choose k:ℤ)*(k:ℤ)^j
  have H : (∑ k ∈ Finset.range (n+1), g k) =
      (-1:ℤ)^n * (9*alt (m+3) - 32*alt (m+2) + 24*alt (m+1)) +
        ∑ k ∈ Finset.range (n+1), (n.choose k:ℤ)*(k:ℤ)^(n-1) := by
    unfold alt
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    dsimp [g]
    rw [sgn k hk,show n-3=m+1 by omega, show n-1=m+3 by omega]
    ring
  rw [H]
  have h1 := alternating_vanish n (m+1) (by omega)
  have h2 := alternating_vanish n (m+2) (by omega)
  have h3 := alternating_vanish n (m+3) (by omega)
  dsimp [alt]
  simp [h1,h2,h3,n]

end XuCoefficients
