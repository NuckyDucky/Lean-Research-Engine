import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

noncomputable section
namespace DOTS.Whidden.Dyadic.ChordRatio
open Real
set_option maxHeartbeats 950000

def endpoint (q : ℝ) := 1 + (q^4-1)^2/8
def gap (q : ℝ) := (q+1/q+2)*(q+1/q)^2/16

variable {c d x y z q : ℝ}

lemma quarter (hs : c+d=1) : 4*c*d ≤ 1 := by
  nlinarith only [sq_nonneg (c-d), congrArg (fun u : ℝ => u^2) hs]

lemma variance (hs : c+d=1) (he : c*y+d*z=x) :
    c*y^2+d*z^2 = x^2 + c*d*(z-y)^2 := by
  rw [← he]
  linear_combination -(c*y^2+d*z^2) * hs

private lemma tangent {t : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    2*sqrt x*(t*sqrt t) ≤ t^2+x*t := by
  have h : 2*sqrt x*sqrt t ≤ t+x := by
    nlinarith only [sq_nonneg (sqrt x - sqrt t), sq_sqrt ht, sq_sqrt hx]
  linarith only [mul_le_mul_of_nonneg_right h ht]

theorem endpoint_cost (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : c+d=1)
    (he : c*y+d*z=x) (hy : 0 < y) (lo : y ≤ x) (hi : x ≤ z) (hu : z ≤ q^4*y) :
    c*(y*sqrt y)+d*(z*sqrt z) ≤ endpoint q*x*sqrt x := by
  have hx := hy.trans_le lo
  have hg : z-y ≤ (q^4-1)*x := by
    have hq : 1 ≤ q^4 := le_of_mul_le_mul_right
      ((one_mul y).le.trans ((lo.trans hi).trans hu)) hy
    exact (by linarith only [hu] : z-y ≤ (q^4-1)*y).trans
      (mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr hq))
  have h1 := pow_le_pow_left₀ (sub_nonneg.mpr (lo.trans hi)) hg 2
  have h2 := mul_le_mul_of_nonneg_right (quarter hs) (sq_nonneg (z-y))
  apply le_of_mul_le_mul_left _ (show 0 < 2*sqrt x by positivity)
  rw [show 2*sqrt x*(endpoint q*x*sqrt x) = 2*endpoint q*x^2 by
    rw [show 2*sqrt x*(endpoint q*x*sqrt x) = 2*endpoint q*x*(sqrt x)^2 by ring,
      sq_sqrt hx.le]; ring]
  unfold endpoint
  linarith only [mul_le_mul_of_nonneg_left (tangent hy.le hx.le) hc,
    mul_le_mul_of_nonneg_left (tangent (hx.le.trans hi) hx.le) hd,
    variance hs he, congrArg (fun u : ℝ => x*u) he, h1, h2]

private lemma geometry {v a : ℝ} (hv : 0 ≤ v) (hq : 4*v ≤ 1) (hx : 0 ≤ x)
    (ha : 0 ≤ a) (h : 64*v*a^4 ≤ x^2) :
    32*v*a^3 ≤ x*sqrt x := by
  have h' : 16*v*a^2 ≤ x := by
    apply (sq_le_sq₀ (by positivity) hx).mp
    linarith only [h, mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ 64*v*a^4)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow x (sqrt x), sq_sqrt hx]
  exact (show (32*v*a^3)^2 = (64*v*a^4)*(16*v*a^2) by ring).le.trans
    (mul_le_mul h h' (by positivity) (sq_nonneg _))

theorem gap_cost {r : ℝ} (hr : 0 < r) (hq : 1 ≤ q) (hrel : r+1 ≤ q*r)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : c+d=1) (he : c*y+d*z=x)
    (hy : y = 4*r^4) (hz : z = 4*(r+1)^4) :
    c*d*(z-y)^2 ≤ 8*gap q*x*sqrt x := by
  have qp : 0 < q := zero_lt_one.trans_le hq
  let W := q+1/q
  let a := r*(r+1)
  have hp : 0 < a := by unfold a; positivity
  have hw : 0 < W := by unfold W; positivity
  have hprod : (r+1)^2+r^2 ≤ W*a := by
    unfold W a
    have h := mul_nonneg (sub_nonneg.mpr hrel)
      (show 0 ≤ q*(r+1)-r by nlinarith [mul_le_mul_of_nonneg_right hq hr.le])
    field_simp
    <;> linarith only [h]
  have hsum : (r+1+r)^2 ≤ (W+2)*a := by
    unfold a at hprod ⊢
    linarith only [hprod]
  have hgap : (z-y)^2 ≤ 16*(W+2)*W^2*a^3 := by
    calc
      _ = 16*((r+1+r)^2 * ((r+1)^2+r^2)^2) := by rw [hy, hz]; ring
      _ ≤ 16*(((W+2)*a) * (W*a)^2) := mul_le_mul_of_nonneg_left
        (mul_le_mul hsum (pow_le_pow_left₀ (by positivity) hprod 2)
          (sq_nonneg _) (by positivity)) (by norm_num)
      _ = _ := by ring
  have hx : 0 ≤ x := by rw [← he, hy, hz]; positivity
  have hgeom : 64*(c*d)*a^4 ≤ x^2 := by
    rw [← he, hy, hz]
    unfold a
    linarith only [sq_nonneg (c*(4*r^4)-d*(4*(r+1)^4))]
  have h := geometry (mul_nonneg hc hd) (by linarith only [quarter hs]) hx hp.le hgeom
  refine (mul_le_mul_of_nonneg_left hgap (mul_nonneg hc hd)).trans ?_
  change _ ≤ 8*((W+2)*W^2/16)*x*sqrt x
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (W+2)*W^2)]

#print axioms endpoint_cost
#print axioms gap_cost
end DOTS.Whidden.Dyadic.ChordRatio
end
