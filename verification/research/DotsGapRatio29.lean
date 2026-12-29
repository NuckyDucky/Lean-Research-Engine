import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace DOTS.Whidden.Dyadic.QuarticScale

theorem sqrt_cost {x t q : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (hq : 1 ≤ q)
    (hu : t ≤ q^4*x) :
    t * Real.sqrt t ≤ q^6*x * Real.sqrt x := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hs : Real.sqrt t ≤ q^2 * Real.sqrt x := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (pow_nonneg hq0 2) (Real.sqrt_nonneg _), ?_⟩
    rw [mul_pow, Real.sq_sqrt hx]
    exact hu.trans_eq (by ring)
  calc
    _ ≤ (q^4*x) * (q^2 * Real.sqrt x) :=
      mul_le_mul hu hs (Real.sqrt_nonneg _) (ht.trans hu)
    _ = _ := by ring

theorem sharp {r x q : ℝ} (hr : 0 < r) (hq : 1 ≤ q) (hrel : r+1 ≤ q*r)
    (hx : 4*r^4 ≤ x) :
    4*(r+1)^4 ≤ q^4*x ∧ (4*(r+1)^4 - 4*r^4)^2 ≤ 32*q^6*x*Real.sqrt x := by
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have hu : 4*(r+1)^4 ≤ q^4*x := by
    calc
      _ ≤ 4*(q*r)^4 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hrel 4) (by norm_num)
      _ = q^4*(4*r^4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)
  refine ⟨hu, ?_⟩
  have hgap : 4*(r+1)^4 - 4*r^4 ≤ 16*(r+1)^3 := by
    apply sub_nonneg.mp
    rw [show 16*(r+1)^3 - (4*(r+1)^4 - 4*r^4) = 24*r^2 + 32*r + 12 by ring]
    positivity
  have hpos : 0 ≤ 4*(r+1)^4 - 4*r^4 := by
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr.le (le_add_of_nonneg_right zero_le_one) 4) (by norm_num))
  have hs : 2*(r+1)^2 ≤ Real.sqrt (4*(r+1)^4) := by
    apply Real.le_sqrt_of_sq_le
    exact le_of_eq (by ring)
  calc
    _ ≤ (16*(r+1)^3)^2 := pow_le_pow_left₀ hpos hgap 2
    _ = 32 * ((4*(r+1)^4) * (2*(r+1)^2)) := by ring
    _ ≤ 32 * ((4*(r+1)^4) * Real.sqrt (4*(r+1)^4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity)) (by norm_num)
    _ ≤ 32 * (q^6*x*Real.sqrt x) :=
      mul_le_mul_of_nonneg_left (sqrt_cost hx0 (by positivity) hq hu) (by norm_num)
    _ = _ := by ring

#print axioms sqrt_cost
#print axioms sharp
end DOTS.Whidden.Dyadic.QuarticScale
