import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Scalar lemmas used in the ordered allocation and its epistemic transfer.
All values and approximation factors in this file are real numbers. -/

namespace EpmmsFairAllocation

noncomputable def factor (β : ℝ) : ℝ := 4 / (2 + 3 * β)

/-- The observer's threshold as a fraction of a nonzero bundle's value.
Here r is the least item value divided by the bundle value. -/
noncomputable def scale (β r : ℝ) : ℝ := max β (min 1 (5 / 7 * (1 + r)))

theorem square_gap : (17 / 12 : ℝ) ^ 2 - 2 = 1 / 144 := by norm_num

theorem strict_epmms_improvement : 2 * (Real.sqrt 2 - 1) < 5 / 6 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  by_contra! h'
  have hprod := mul_nonneg (show 0 ≤ Real.sqrt 2 - 17 / 12 by linarith)
    (show 0 ≤ Real.sqrt 2 + 17 / 12 by positivity)
  nlinarith [square_gap]

theorem tradeoff_bounds {β : ℝ} (lo : 14 / 15 ≤ β) (hi : β ≤ 1) :
    4 / 5 ≤ factor β ∧ factor β ≤ 5 / 6 := by
  have h : 0 < 2 + 3 * β := by linarith
  exact ⟨(le_div_iff₀ h).2 (by linarith), (div_le_iff₀ h).2 (by linarith)⟩

theorem tradeoff_points :
    factor (14 / 15) = 5 / 6 ∧ factor (19 / 20) = 80 / 97 ∧ factor 1 = 4 / 5 := by
  norm_num [factor]

theorem common_level_gain {β : ℝ} (lo : 14 / 15 ≤ β) (hi : β < 1) :
    4 / (4 + β) < factor β := by
  exact div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)

theorem exact_baseline_comparison :
    (16 - 2 * Real.sqrt 19) / 9 < 80 / 97 ∧
    14 / 15 < (2 * Real.sqrt 19 - 4) / 5 ∧ (2 * Real.sqrt 19 - 4) / 5 < 19 / 20 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 19)
  have lo : 13 / 3 < Real.sqrt 19 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 13 / 3 + Real.sqrt 19 by positivity)]
  have hi : Real.sqrt 19 < 35 / 8 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ Real.sqrt 19 + 35 / 8 by positivity)]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem scale_bounds {β r : ℝ} (h : β ≤ 1) : β ≤ scale β r ∧ scale β r ≤ 1 :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

theorem small_predecessor {β r b g u : ℝ} (hb : 0 ≤ b) (hr : r ≤ 2 / 5)
    (hg : g ≤ r * b) (hsource : scale β r * b ≤ u) : b + g ≤ 7 / 5 * u := by
  have h : 5 / 7 * (1 + r) ≤ 1 := by linarith
  have hscale : 5 / 7 * (1 + r) ≤ scale β r := by
    unfold scale
    rw [min_eq_right h]
    exact le_max_right _ _
  nlinarith [mul_le_mul_of_nonneg_right hscale hb]

theorem large_predecessor {β r : ℝ} (hβ : β ≤ 1) (hr : 2 / 5 ≤ r) :
    scale β r = 1 := by
  unfold scale
  rw [min_eq_left (by linarith), max_eq_right hβ]

theorem small_rival_cut {w j M : ℝ} (hj : j ≤ 7 / 5 * w) (hcut : 2 * M ≤ w + j) :
    5 / 6 * M ≤ w := by linarith

theorem two_own_goods_cut {w P Q d : ℝ} (horder : P ≤ Q) (hthree : 3 * d ≤ Q)
    (hlocal : P + Q - d ≤ 2 * w) : 5 / 6 * P ≤ w := by linarith

theorem received_shape {β r : ℝ} (hβ : 14 / 15 ≤ β) (h : β < scale β r) :
    23 / 75 < r ∧ scale β r ≤ 4 / 5 + r / 2 := by
  have hmin : β < min 1 (5 / 7 * (1 + r)) :=
    (lt_max_iff.mp h).resolve_left (lt_irrefl _)
  rw [scale, max_eq_right hmin.le]
  have hlin := lt_of_lt_of_le hmin (min_le_right _ _)
  constructor
  · linarith
  · by_cases hr : r ≤ 2 / 5
    · exact (min_le_right _ _).trans (by linarith)
    · exact (min_le_left _ _).trans (by linarith)

theorem baseline_exchange {β w u j M : ℝ} (hβ : 14 / 15 ≤ β) (hedge : u ≤ β * w)
    (hj : j ≤ 3 / 2 * u) (hcut : 2 * M ≤ w + j) : factor β * M ≤ w := by
  rw [factor, div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 2 + 3 * β)]
  nlinarith

theorem singleton_exchange {r w g M : ℝ} (hw : 0 ≤ w) (hr : 23 / 75 < r)
    (hg : 2 * g ≤ w) (hcut : M ≤ (1 - r) * w + g) : 5 / 6 * M ≤ w := by
  nlinarith [mul_le_mul_of_nonneg_right hr.le hw]

theorem pair_exchange {r s w b g M : ℝ} (hw : 0 ≤ w) (hs : s ≤ 4 / 5 + r / 2)
    (hb : b ≤ s * w) (hcut : M ≤ (1 - r) * w + b - g)
    (htotal : 2 * M ≤ w + b + g) : 5 / 6 * M ≤ w := by
  nlinarith [mul_le_mul_of_nonneg_right hs hw]

/-- Covers both later additions to a received bundle and the total increase
when ordered positions are matched to an agent's actual goods. -/
theorem own_value_transfer {α w M M' δ : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1)
    (hδ : 0 ≤ δ) (hshare : M' ≤ M + δ) (hown : α * M ≤ w) :
    α * M' ≤ w + δ := by
  nlinarith [mul_le_mul_of_nonneg_left hshare ha, mul_le_mul_of_nonneg_right ha' hδ]

theorem ordered_obstruction_gap :
    (333691 / 334720 : ℝ) < 997 / 1000 ∧ (997 / 1000 : ℝ) < 31873 / 31874 := by
  norm_num

#print axioms square_gap
#print axioms strict_epmms_improvement
#print axioms tradeoff_bounds
#print axioms tradeoff_points
#print axioms common_level_gain
#print axioms exact_baseline_comparison
#print axioms scale_bounds
#print axioms small_predecessor
#print axioms large_predecessor
#print axioms small_rival_cut
#print axioms two_own_goods_cut
#print axioms received_shape
#print axioms baseline_exchange
#print axioms singleton_exchange
#print axioms pair_exchange
#print axioms own_value_transfer
#print axioms ordered_obstruction_gap

end EpmmsFairAllocation
