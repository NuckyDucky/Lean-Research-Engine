import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cubic grid arithmetic over real endpoints. This module contains no
field estimates and makes no assumption about the weights on the grid. -/
noncomputable section
namespace DOTS.Whidden.Dyadic.CubeScale
open Real

theorem ratio {r : ℝ} (hr : 1 ≤ r) :
    4*(r+1)^3 ≤ 8*(4*r^3) := by
  have h := pow_le_pow_left₀ (by linarith : 0 ≤ r+1)
    (by linarith : r+1 ≤ 2*r) 3
  linarith only [h]

theorem log_bound {r : ℝ} (hr : 1 ≤ r) :
    log (4*(r+1)^3) ≤ 6*sqrt r := by
  have hp : 0 < r := by linarith
  have h := Real.log_le_log (by positivity : 0 < 4*(r+1)^3) (ratio hr)
  rw [show 8*(4*r^3) = (2:ℝ)^5*r^3 by ring,
    Real.log_mul (by norm_num : (2:ℝ)^5 ≠ 0) (by positivity : r^3 ≠ 0),
    Real.log_pow 2 5, Real.log_pow r 3] at h
  have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hp)
  rw [Real.log_sqrt hp.le] at hs
  push_cast at h
  linarith only [h, hs, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem gap_bound {r x : ℝ} (hr : 1 ≤ r) (hx : 4*r^3 ≤ x) :
    (4*(r+1)^3 - 4*r^3)^2 * log (4*(r+1)^3) ≤ 588*x*sqrt x := by
  have hp : 0 < r := by linarith
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have h0 : 0 ≤ 4*(r+1)^3 - 4*r^3 := by
    nlinarith only [hp, sq_nonneg r]
  have h1 : 4*(r+1)^3 - 4*r^3 ≤ 28*r^2 := by
    nlinarith only [hr, mul_nonneg hp.le (sub_nonneg.mpr hr)]
  have hs : 2*r*sqrt r ≤ sqrt x := by
    apply (Real.le_sqrt (by positivity) hx0).mpr
    rw [mul_pow, Real.sq_sqrt hp.le]
    linarith only [hx]
  calc
    _ ≤ (4*(r+1)^3 - 4*r^3)^2 * (6*sqrt r) :=
      mul_le_mul_of_nonneg_left (log_bound hr) (sq_nonneg _)
    _ ≤ (28*r^2)^2 * (6*sqrt r) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) (by positivity)
    _ = 588*(4*r^3)*(2*r*sqrt r) := by ring
    _ ≤ 588*x*sqrt x := mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num))
      hs (by positivity) (by positivity)

/-- Choose the right interval at an exact cubic knot. -/
theorem bracket (N : ℕ) {x : ℝ} (hx : 4*((N:ℝ)+1)^3 ≤ x) :
    ∃ n : ℕ, N ≤ n ∧
      let y := 4*(n:ℝ)^3
      let z := 4*((n:ℝ)+1)^3
      0 < y ∧ y ≤ x ∧ x ≤ z ∧ z ≤ 8*x ∧ (z-y)^2*log z ≤ 588*x*sqrt x := by
  classical
  have ex : ∃ m : ℕ, x < 4*((m:ℝ)+1)^3 := by
    obtain ⟨m,hm⟩ := exists_nat_gt x
    refine ⟨m, ?_⟩
    have hm0 : 0 ≤ (m:ℝ) := by positivity
    nlinarith only [hm, hm0, sq_nonneg (m:ℝ), pow_nonneg hm0 3]
  let n := Nat.find ex
  have hu : x < 4*((n:ℝ)+1)^3 := Nat.find_spec ex
  have hn : N < n := by
    by_contra! h
    have h' : (n:ℝ) ≤ N := by exact_mod_cast h
    have he := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)+1)
      (by linarith : (n:ℝ)+1 ≤ (N:ℝ)+1) 3
    linarith only [hu,hx,he]
  have hr : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hl : 4*(n:ℝ)^3 ≤ x := by
    have hmin : ¬ x < 4*(((n-1:ℕ):ℝ)+1)^3 :=
      Nat.find_min ex (show n-1 < n by omega)
    rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one, sub_add_cancel] at hmin
    exact le_of_not_gt hmin
  have hp : 0 < (n:ℝ) := by linarith
  exact ⟨n, hn.le, (by positivity : 0 < 4*(n:ℝ)^3), hl, hu.le, (ratio hr).trans
    (mul_le_mul_of_nonneg_left hl (by norm_num)), gap_bound hr hl⟩

#print axioms ratio
#print axioms log_bound
#print axioms gap_bound
#print axioms bracket
end DOTS.Whidden.Dyadic.CubeScale
