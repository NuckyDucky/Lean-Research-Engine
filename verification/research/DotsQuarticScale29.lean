import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Arithmetic for the quartic sampling grid, independent of any weight estimate. -/
namespace DOTS.Whidden.Dyadic.QuarticScale
open Real

theorem gap {r : ℝ} (hr : 8 ≤ r) :
    4*(r+1)^4 - 4*r^4 ≤ 20*r^3 := by
  have h : 0 ≤ r-8 := sub_nonneg.mpr hr
  linarith only [h, sq_nonneg (r-8), pow_nonneg h 3]

theorem ratio {r : ℝ} (hr : 8 ≤ r) : 4*(r+1)^4 ≤ 8*(4*r^4) := by
  have h := mul_nonneg (pow_nonneg (by linarith : 0 ≤ r) 3) (sub_nonneg.mpr hr)
  linarith only [gap hr, h, pow_nonneg (by linarith : 0 ≤ r) 3]

theorem gap_bound {r x : ℝ} (hr : 8 ≤ r) (hx : 4*r^4 ≤ x) :
    (4*(r+1)^4 - 4*r^4)^2 ≤ 50*x*sqrt x := by
  have hp : 0 < r := by linarith
  have hx0 : 0 ≤ x := (by positivity : 0 ≤ 4*r^4).trans hx
  have hg : 0 ≤ 4*(r+1)^4 - 4*r^4 := sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (by linarith : r ≤ r+1) 4)
      (by norm_num))
  have hs : 2*r^2 ≤ sqrt x := by
    apply (Real.le_sqrt (by positivity) hx0).mpr
    linarith only [hx]
  calc
    _ ≤ (20*r^3)^2 := pow_le_pow_left₀ hg (gap hr) 2
    _ = 50*(4*r^4)*(2*r^2) := by ring
    _ ≤ 50*x*sqrt x := mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num))
      hs (by positivity) (by positivity)

/-- The least strictly greater upper knot chooses the right cell at equality. -/
theorem bracket (N : ℕ) {x : ℝ} (hx : 4*(((max N 8 : ℕ) : ℝ)+1)^4 ≤ x) :
    ∃ n : ℕ, max N 8 ≤ n ∧
      let y := 4*(n:ℝ)^4
      let z := 4*((n:ℝ)+1)^4
      0 < y ∧ y ≤ x ∧ x ≤ z ∧ z ≤ 8*x ∧ (z-y)^2 ≤ 50*x*sqrt x := by
  classical
  have ex : ∃ m : ℕ, x < 4*((m:ℝ)+1)^4 := by
    obtain ⟨m,hm⟩ := exists_nat_gt x
    refine ⟨m, ?_⟩
    have h : 0 ≤ (m:ℝ) := by positivity
    linarith only [hm, h, sq_nonneg (m:ℝ), pow_nonneg h 3, pow_nonneg h 4]
  let n := Nat.find ex
  have hu : x < 4*((n:ℝ)+1)^4 := Nat.find_spec ex
  have hn : max N 8 < n := by
    apply lt_of_not_ge
    intro h
    have hc : (n:ℝ) ≤ ((max N 8 : ℕ) : ℝ) := by exact_mod_cast h
    have he := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)+1)
      (by linarith only [hc] : (n:ℝ)+1 ≤ ((max N 8 : ℕ) : ℝ)+1) 4
    linarith only [hu,hx,he]
  have hr : 8 ≤ (n:ℝ) := by exact_mod_cast (show 8 ≤ n by omega)
  have hl : 4*(n:ℝ)^4 ≤ x := by
    have hmin : ¬ x < 4*(((n-1:ℕ):ℝ)+1)^4 :=
      Nat.find_min ex (show n-1 < n by omega)
    rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one, sub_add_cancel] at hmin
    exact le_of_not_gt hmin
  have hp : 0 < (n:ℝ) := by linarith
  exact ⟨n, hn.le, (by positivity : 0 < 4*(n:ℝ)^4), hl, hu.le,
    (ratio hr).trans (mul_le_mul_of_nonneg_left hl (by norm_num)), gap_bound hr hl⟩

#print axioms gap
#print axioms ratio
#print axioms gap_bound
#print axioms bracket
end DOTS.Whidden.Dyadic.QuarticScale
