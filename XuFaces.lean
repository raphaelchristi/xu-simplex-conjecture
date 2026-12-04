module

public import XuReduction
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! Xu's recurrence on segments from the origin to face barycentres.
The recurrence index k denotes degree k + 3. -/
namespace XuFaces
open TAMA.XuReduction
open scoped BigOperators

theorem elementary_on_face {d : ℕ} (S : Finset (Fin d)) (t : ℝ) (j : ℕ) :
    elementary (fun i => if i ∈ S then t else 0) j =
      (S.card.choose j : ℝ) * t ^ j := by
  classical
  unfold elementary
  rw [← Finset.sum_subset (Finset.powersetCard_mono (Finset.subset_univ S))]
  · calc
      _ = ∑ _ ∈ S.powersetCard j, t ^ j := by
        apply Finset.sum_congr rfl
        intro U hU
        obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hU
        rw [Finset.prod_ite_zero, if_pos (show ∀ i ∈ U, i ∈ S from fun i hi => hsub hi), Finset.prod_const, hcard]
      _ = _ := by simp [Finset.card_powersetCard]
  · intro U hU hUS
    rw [Finset.prod_ite_zero, if_neg]
    intro h
    exact hUS (Finset.mem_powersetCard.mpr ⟨h, (Finset.mem_powersetCard.mp hU).2⟩)

private noncomputable def eFace (r j : ℕ) (t : ℝ) : ℝ := (r.choose j : ℝ) * t^j

private noncomputable def faceT (r : ℕ) (t : ℝ) : ℕ → ℝ
  | 0 => 72 * eFace r 3 t - 4 * eFace r 1 t + 4 * (eFace r 1 t)^2 - 8 * eFace r 2 t + 1
  | k+1 => (paperR (k+4) : ℝ) * eFace r (k+4) t - faceT r t k

private theorem eval_face {d : ℕ} (S : Finset (Fin d)) (t : ℝ) (k : ℕ) :
    originalT (fun i => if i ∈ S then t else 0) k = faceT S.card t k := by
  induction k with
  | zero => simp only [originalT, faceT, elementary_on_face, eFace]
  | succ k ih => simp only [originalT, faceT, elementary_on_face, ih, eFace]

private theorem stable_abs (r a b : ℕ) (t : ℝ) (hab : a ≤ b) (hr : r ≤ a+3) :
    |faceT r t b| = |faceT r t a| := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    have hz : r.choose (b+4) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simpa only [faceT, eFace, hz, Nat.cast_zero, zero_mul, mul_zero, zero_sub, abs_neg] using ih

private theorem r4 : paperR 4 = 896 := by decide
private theorem r5 : paperR 5 = 14400 := by decide
private theorem r6 : paperR 6 = 283392 := by decide
private theorem r7 : paperR 7 = 6598144 := by decide
private theorem r8 : paperR 8 = 177373184 := by decide
private theorem r9 : paperR 9 = 5406289920 := by decide
private theorem r10 : paperR 10 = 184223744000 := by decide
private theorem r11 : paperR 11 = 6939874934784 := by decide

private theorem face_0 (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |faceT 0 (s / 0) 8| ≤ 1 := by
  have ht : 0 ≤ 1 - s := sub_nonneg.mpr h1
  have lo : 0 ≤ 1 + faceT 0 (s / 0) 8 := by
    calc
      0 ≤ 2 * s^0 * (1-s)^2 + 4 * s^1 * (1-s)^1 + 2 * s^2 * (1-s)^0 := by positivity
      _ = _ := by
        norm_num [faceT, eFace, Nat.choose, r4, r5, r6, r7, r8, r9, r10, r11]
        all_goals ring
  have hi : 0 ≤ 1 - faceT 0 (s / 0) 8 := by
    calc
      0 ≤ (0 : ℝ) := by positivity
      _ = _ := by
        norm_num [faceT, eFace, Nat.choose, r4, r5, r6, r7, r8, r9, r10, r11]
  exact abs_le.mpr ⟨by linarith only [lo], by linarith only [hi]⟩

private theorem face_1 (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |faceT 1 (s / 1) 8| ≤ 1 := by
  have ht : 0 ≤ 1 - s := sub_nonneg.mpr h1
  have lo : 0 ≤ 1 + faceT 1 (s / 1) 8 := by
    calc
      0 ≤ 2 * s^0 * (1-s)^2 + 2 * s^2 * (1-s)^0 := by positivity
      _ = _ := by
        norm_num [faceT, eFace, Nat.choose, r4, r5, r6, r7, r8, r9, r10, r11]
        all_goals ring
  have hi : 0 ≤ 1 - faceT 1 (s / 1) 8 := by
    calc
      0 ≤ 4 * s^1 * (1-s)^1 := by positivity
      _ = _ := by
        norm_num [faceT, eFace, Nat.choose, r4, r5, r6, r7, r8, r9, r10, r11]
        all_goals ring
  exact abs_le.mpr ⟨by linarith only [lo], by linarith only [hi]⟩

private theorem face_2 (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |faceT 2 (s / 2) 8| ≤ 1 := by
  have ht : 0 ≤ 1 - s := sub_nonneg.mpr h1
  have lo : 0 ≤ 1 + faceT 2 (s / 2) 8 := by
    calc
      0 ≤ 2 * s^0 * (1-s)^2 := by positivity
      _ = _ := by
        norm_num [faceT, eFace, Nat.choose, r4, r5, r6, r7, r8, r9, r10, r11]
        all_goals ring
  have hi : 0 ≤ 1 - faceT 2 (s / 2) 8 := by
    calc
      0 ≤ 4 * s^1 * (1-s)^1 + 2 * s^2 * (1-s)^0 := by positivity
      _ = _ := by
        norm_num [faceT, eFace, Nat.choose, r4, r5, r6, r7, r8, r9, r10, r11]
        all_goals ring
  exact abs_le.mpr ⟨by linarith only [lo], by linarith only [hi]⟩

private theorem face_3 (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |faceT 3 (s / 3) 8| ≤ 1 := by
  have ht : 0 ≤ 1 - s := sub_nonneg.mpr h1
  have lo : 0 ≤ 1 + faceT 3 (s / 3) 8 := by
    calc
      0 ≤ 2 * s^0 * (1-s)^4 + 4 * s^1 * (1-s)^3 + (4/3 : ℝ) * s^2 * (1-s)^2 + (4/3 : ℝ) * s^3 * (1-s)^1 + 2 * s^4 * (1-s)^0 := by positivity
      _ = _ := by
        norm_num [faceT, eFace, Nat.choose, r4, r5, r6, r7, r8, r9, r10, r11]
        all_goals ring
  have hi : 0 ≤ 1 - faceT 3 (s / 3) 8 := by
    calc
      0 ≤ 4 * s^1 * (1-s)^3 + (32/3 : ℝ) * s^2 * (1-s)^2 + (20/3 : ℝ) * s^3 * (1-s)^1 := by positivity
      _ = _ := by
        norm_num [faceT, eFace, Nat.choose, r4, r5, r6, r7, r8, r9, r10, r11]
        all_goals ring
  exact abs_le.mpr ⟨by linarith only [lo], by linarith only [hi]⟩

private theorem face_4 (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |faceT 4 (s / 4) 8| ≤ 1 := by
  have ht : 0 ≤ 1 - s := sub_nonneg.mpr h1
  have lo : 0 ≤ 1 + faceT 4 (s / 4) 8 := by
    calc
      0 ≤ 2 * s^0 * (1-s)^4 + 4 * s^1 * (1-s)^3 + 1 * s^2 * (1-s)^2 + (5/2 : ℝ) * s^3 * (1-s)^1 := by positivity
      _ = _ := by
        norm_num [faceT, eFace, Nat.choose, r4, r5, r6, r7, r8, r9, r10, r11]
        all_goals ring
  have hi : 0 ≤ 1 - faceT 4 (s / 4) 8 := by
    calc
      0 ≤ 4 * s^1 * (1-s)^3 + 11 * s^2 * (1-s)^2 + (11/2 : ℝ) * s^3 * (1-s)^1 + 2 * s^4 * (1-s)^0 := by positivity
      _ = _ := by
        norm_num [faceT, eFace, Nat.choose, r4, r5, r6, r7, r8, r9, r10, r11]
        all_goals ring
  exact abs_le.mpr ⟨by linarith only [lo], by linarith only [hi]⟩

private theorem face_5 (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |faceT 5 (s / 5) 8| ≤ 1 := by
  have ht : 0 ≤ 1 - s := sub_nonneg.mpr h1
  have lo : 0 ≤ 1 + faceT 5 (s / 5) 8 := by
    calc
      0 ≤ 2 * s^0 * (1-s)^5 + 6 * s^1 * (1-s)^4 + (24/5 : ℝ) * s^2 * (1-s)^3 + (104/25 : ℝ) * s^3 * (1-s)^2 + (94/125 : ℝ) * s^4 * (1-s)^1 + 2 * s^5 * (1-s)^0 := by positivity
      _ = _ := by
        norm_num [faceT, eFace, Nat.choose, r4, r5, r6, r7, r8, r9, r10, r11]
        all_goals ring
  have hi : 0 ≤ 1 - faceT 5 (s / 5) 8 := by
    calc
      0 ≤ 4 * s^1 * (1-s)^4 + (76/5 : ℝ) * s^2 * (1-s)^3 + (396/25 : ℝ) * s^3 * (1-s)^2 + (1156/125 : ℝ) * s^4 * (1-s)^1 := by positivity
      _ = _ := by
        norm_num [faceT, eFace, Nat.choose, r4, r5, r6, r7, r8, r9, r10, r11]
        all_goals ring
  exact abs_le.mpr ⟨by linarith only [lo], by linarith only [hi]⟩

private theorem face_6 (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |faceT 6 (s / 6) 8| ≤ 1 := by
  have ht : 0 ≤ 1 - s := sub_nonneg.mpr h1
  have lo : 0 ≤ 1 + faceT 6 (s / 6) 8 := by
    calc
      0 ≤ 2 * s^0 * (1-s)^6 + 8 * s^1 * (1-s)^5 + (32/3 : ℝ) * s^2 * (1-s)^4 + (28/3 : ℝ) * s^3 * (1-s)^3 + (98/27 : ℝ) * s^4 * (1-s)^2 + (136/27 : ℝ) * s^5 * (1-s)^1 := by positivity
      _ = _ := by
        norm_num [faceT, eFace, Nat.choose, r4, r5, r6, r7, r8, r9, r10, r11]
        all_goals ring
  have hi : 0 ≤ 1 - faceT 6 (s / 6) 8 := by
    calc
      0 ≤ 4 * s^1 * (1-s)^5 + (58/3 : ℝ) * s^2 * (1-s)^4 + (92/3 : ℝ) * s^3 * (1-s)^3 + (712/27 : ℝ) * s^4 * (1-s)^2 + (188/27 : ℝ) * s^5 * (1-s)^1 + 2 * s^6 * (1-s)^0 := by positivity
      _ = _ := by
        norm_num [faceT, eFace, Nat.choose, r4, r5, r6, r7, r8, r9, r10, r11]
        all_goals ring
  exact abs_le.mpr ⟨by linarith only [lo], by linarith only [hi]⟩

private theorem face_7 (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |faceT 7 (s / 7) 8| ≤ 1 := by
  have ht : 0 ≤ 1 - s := sub_nonneg.mpr h1
  have lo : 0 ≤ 1 + faceT 7 (s / 7) 8 := by
    calc
      0 ≤ 2 * s^0 * (1-s)^7 + 10 * s^1 * (1-s)^6 + (130/7 : ℝ) * s^2 * (1-s)^5 + (990/49 : ℝ) * s^3 * (1-s)^4 + (590/49 : ℝ) * s^4 * (1-s)^3 + (25462/2401 : ℝ) * s^5 * (1-s)^2 + (36718/16807 : ℝ) * s^6 * (1-s)^1 + 2 * s^7 * (1-s)^0 := by positivity
      _ = _ := by
        norm_num [faceT, eFace, Nat.choose, r4, r5, r6, r7, r8, r9, r10, r11]
        all_goals ring
  have hi : 0 ≤ 1 - faceT 7 (s / 7) 8 := by
    calc
      0 ≤ 4 * s^1 * (1-s)^6 + (164/7 : ℝ) * s^2 * (1-s)^5 + (2440/49 : ℝ) * s^3 * (1-s)^4 + (2840/49 : ℝ) * s^4 * (1-s)^3 + (75380/2401 : ℝ) * s^5 * (1-s)^2 + (198580/16807 : ℝ) * s^6 * (1-s)^1 := by positivity
      _ = _ := by
        norm_num [faceT, eFace, Nat.choose, r4, r5, r6, r7, r8, r9, r10, r11]
        all_goals ring
  exact abs_le.mpr ⟨by linarith only [lo], by linarith only [hi]⟩

private theorem face_8 (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |faceT 8 (s / 8) 8| ≤ 1 := by
  have ht : 0 ≤ 1 - s := sub_nonneg.mpr h1
  have lo : 0 ≤ 1 + faceT 8 (s / 8) 8 := by
    calc
      0 ≤ 2 * s^0 * (1-s)^8 + 12 * s^1 * (1-s)^7 + (57/2 : ℝ) * s^2 * (1-s)^6 + (311/8 : ℝ) * s^3 * (1-s)^5 + (505/16 : ℝ) * s^4 * (1-s)^4 + (1543/64 : ℝ) * s^5 * (1-s)^3 + (2543/256 : ℝ) * s^6 * (1-s)^2 + (3883/512 : ℝ) * s^7 * (1-s)^1 := by positivity
      _ = _ := by
        norm_num [faceT, eFace, Nat.choose, r4, r5, r6, r7, r8, r9, r10, r11]
        all_goals ring
  have hi : 0 ≤ 1 - faceT 8 (s / 8) 8 := by
    calc
      0 ≤ 4 * s^1 * (1-s)^7 + (55/2 : ℝ) * s^2 * (1-s)^6 + (585/8 : ℝ) * s^3 * (1-s)^5 + (1735/16 : ℝ) * s^4 * (1-s)^4 + (5625/64 : ℝ) * s^5 * (1-s)^3 + (11793/256 : ℝ) * s^6 * (1-s)^2 + (4309/512 : ℝ) * s^7 * (1-s)^1 + 2 * s^8 * (1-s)^0 := by positivity
      _ = _ := by
        norm_num [faceT, eFace, Nat.choose, r4, r5, r6, r7, r8, r9, r10, r11]
        all_goals ring
  exact abs_le.mpr ⟨by linarith only [lo], by linarith only [hi]⟩

private theorem face_9 (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |faceT 9 (s / 9) 8| ≤ 1 := by
  have ht : 0 ≤ 1 - s := sub_nonneg.mpr h1
  have lo : 0 ≤ 1 + faceT 9 (s / 9) 8 := by
    calc
      0 ≤ 2 * s^0 * (1-s)^9 + 14 * s^1 * (1-s)^8 + (364/9 : ℝ) * s^2 * (1-s)^7 + (1820/27 : ℝ) * s^3 * (1-s)^6 + (50960/729 : ℝ) * s^4 * (1-s)^5 + (4592/81 : ℝ) * s^5 * (1-s)^4 + (206836/6561 : ℝ) * s^6 * (1-s)^3 + (11346988/531441 : ℝ) * s^7 * (1-s)^2 + (17324158/4782969 : ℝ) * s^8 * (1-s)^1 + 2 * s^9 * (1-s)^0 := by positivity
      _ = _ := by
        norm_num [faceT, eFace, Nat.choose, r4, r5, r6, r7, r8, r9, r10, r11]
        all_goals ring
  have hi : 0 ≤ 1 - faceT 9 (s / 9) 8 := by
    calc
      0 ≤ 4 * s^1 * (1-s)^8 + (284/9 : ℝ) * s^2 * (1-s)^7 + (2716/27 : ℝ) * s^3 * (1-s)^6 + (132748/729 : ℝ) * s^4 * (1-s)^5 + (15820/81 : ℝ) * s^5 * (1-s)^4 + (895412/6561 : ℝ) * s^6 * (1-s)^3 + (26916764/531441 : ℝ) * s^7 * (1-s)^2 + (68769284/4782969 : ℝ) * s^8 * (1-s)^1 := by positivity
      _ = _ := by
        norm_num [faceT, eFace, Nat.choose, r4, r5, r6, r7, r8, r9, r10, r11]
        all_goals ring
  exact abs_le.mpr ⟨by linarith only [lo], by linarith only [hi]⟩

private theorem face_10 (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |faceT 10 (s / 10) 8| ≤ 1 := by
  have ht : 0 ≤ 1 - s := sub_nonneg.mpr h1
  have lo : 0 ≤ 1 + faceT 10 (s / 10) 8 := by
    calc
      0 ≤ 2 * s^0 * (1-s)^10 + 16 * s^1 * (1-s)^9 + (272/5 : ℝ) * s^2 * (1-s)^8 + (2696/25 : ℝ) * s^3 * (1-s)^7 + (17108/125 : ℝ) * s^4 * (1-s)^6 + (15904/125 : ℝ) * s^5 * (1-s)^5 + (269024/3125 : ℝ) * s^6 * (1-s)^4 + (882632/15625 : ℝ) * s^7 * (1-s)^3 + (1556354/78125 : ℝ) * s^8 * (1-s)^2 + (791792/78125 : ℝ) * s^9 * (1-s)^1 := by positivity
      _ = _ := by
        norm_num [faceT, eFace, Nat.choose, r4, r5, r6, r7, r8, r9, r10, r11]
        all_goals ring
  have hi : 0 ≤ 1 - faceT 10 (s / 10) 8 := by
    calc
      0 ≤ 4 * s^1 * (1-s)^9 + (178/5 : ℝ) * s^2 * (1-s)^8 + (3304/25 : ℝ) * s^3 * (1-s)^7 + (35392/125 : ℝ) * s^4 * (1-s)^6 + (47096/125 : ℝ) * s^5 * (1-s)^5 + (1043476/3125 : ℝ) * s^6 * (1-s)^4 + (2867368/15625 : ℝ) * s^7 * (1-s)^3 + (5474896/78125 : ℝ) * s^8 * (1-s)^2 + (770708/78125 : ℝ) * s^9 * (1-s)^1 + 2 * s^10 * (1-s)^0 := by positivity
      _ = _ := by
        norm_num [faceT, eFace, Nat.choose, r4, r5, r6, r7, r8, r9, r10, r11]
        all_goals ring
  exact abs_le.mpr ⟨by linarith only [lo], by linarith only [hi]⟩

private theorem face_11 (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |faceT 11 (s / 11) 8| ≤ 1 := by
  have ht : 0 ≤ 1 - s := sub_nonneg.mpr h1
  have lo : 0 ≤ 1 + faceT 11 (s / 11) 8 := by
    calc
      0 ≤ 2 * s^0 * (1-s)^11 + 18 * s^1 * (1-s)^10 + (774/11 : ℝ) * s^2 * (1-s)^9 + (19626/121 : ℝ) * s^3 * (1-s)^8 + (325164/1331 : ℝ) * s^4 * (1-s)^7 + (3871140/14641 : ℝ) * s^5 * (1-s)^6 + (34061916/161051 : ℝ) * s^6 * (1-s)^5 + (257964324/1771561 : ℝ) * s^7 * (1-s)^4 + (1385027406/19487171 : ℝ) * s^8 * (1-s)^3 + (7803623114/214358881 : ℝ) * s^9 * (1-s)^2 + (11934812638/2357947691 : ℝ) * s^10 * (1-s)^1 + 2 * s^11 * (1-s)^0 := by positivity
      _ = _ := by
        norm_num [faceT, eFace, Nat.choose, r4, r5, r6, r7, r8, r9, r10, r11]
        all_goals ring
  have hi : 0 ≤ 1 - faceT 11 (s / 11) 8 := by
    calc
      0 ≤ 4 * s^1 * (1-s)^10 + (436/11 : ℝ) * s^2 * (1-s)^9 + (20304/121 : ℝ) * s^3 * (1-s)^8 + (553296/1331 : ℝ) * s^4 * (1-s)^7 + (9657144/14641 : ℝ) * s^5 * (1-s)^6 + (114749208/161051 : ℝ) * s^6 * (1-s)^5 + (911265936/1771561 : ℝ) * s^7 * (1-s)^4 + (5045739024/19487171 : ℝ) * s^8 * (1-s)^3 + (15775853796/214358881 : ℝ) * s^9 * (1-s)^2 + (39940036564/2357947691 : ℝ) * s^10 * (1-s)^1 := by positivity
      _ = _ := by
        norm_num [faceT, eFace, Nat.choose, r4, r5, r6, r7, r8, r9, r10, r11]
        all_goals ring
  exact abs_le.mpr ⟨by linarith only [lo], by linarith only [hi]⟩

/-- Xu's bound holds in every ambient dimension ≥ 6 along each segment to
the barycentre of any face with at most eleven active coordinates. -/
theorem xu_bound_on_face_rays {d : ℕ} (hd : 6 ≤ d) (S : Finset (Fin d))
    (hS : S.card ≤ 11) (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |originalT (fun i => if i ∈ S then s / (S.card : ℝ) else 0) (d-3)| ≤ 1 := by
  rw [eval_face]
  have hcard : S.card ≤ d := by simpa using S.card_le_univ
  have heq : ∀ t : ℝ, |faceT S.card t (d-3)| = |faceT S.card t 8| := by
    intro t
    by_cases le : d-3 ≤ 8
    · exact (stable_abs _ _ _ t le (by omega)).symm
    · exact stable_abs _ _ _ t (by omega) (by omega)
  rw [heq]
  generalize hr : S.card = r at *
  interval_cases r
  · simpa only [Nat.cast_zero] using face_0 s h0 h1
  · simpa only [Nat.cast_one] using face_1 s h0 h1
  · exact face_2 s h0 h1
  · exact face_3 s h0 h1
  · exact face_4 s h0 h1
  · exact face_5 s h0 h1
  · exact face_6 s h0 h1
  · exact face_7 s h0 h1
  · exact face_8 s h0 h1
  · exact face_9 s h0 h1
  · exact face_10 s h0 h1
  · exact face_11 s h0 h1

end XuFaces
