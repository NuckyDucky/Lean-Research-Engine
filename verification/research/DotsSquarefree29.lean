import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! A finite squarefree harmonic denominator. A choice of one square
factorization per integer suffices, since multiplication recovers the input. -/
noncomputable section
namespace DOTS.Whidden.Dyadic.SquarefreeSum
open Finset

def D (Q : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 Q).filter Squarefree, (1:ℝ)/d

theorem one_le {Q : ℕ} (hQ : 1 ≤ Q) : 1 ≤ D Q := by
  have h : 1 ∈ (Icc 1 Q).filter Squarefree :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hQ⟩, squarefree_one⟩
  simpa [D] using single_le_sum (f := fun d : ℕ => (1:ℝ)/d)
    (fun d _ => by positivity) h

theorem squares {Q : ℕ} (hQ : 1 ≤ Q) :
    (∑ b ∈ Icc 1 Q, (1:ℝ)/(b:ℝ)^2) ≤ 2 - 1/(Q:ℝ) := by
  induction Q, hQ using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have step : 1/((n:ℝ)+1)^2 ≤ 1/(n:ℝ) - 1/((n:ℝ)+1) := by
      field_simp
      <;> linarith
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1), Nat.cast_add, Nat.cast_one]
    linarith only [ih,step]

theorem rectangle (Q : ℕ) :
    (∑ n ∈ Icc 1 Q, (1:ℝ)/n) ≤
      (∑ b ∈ Icc 1 Q, (1:ℝ)/(b:ℝ)^2) * D Q := by
  classical
  choose b d h using (fun n : ℕ => exists_sq_mul_squarefree n)
  let e : ℕ → ℕ × ℕ := fun n => (b n, d n)
  let W : ℕ × ℕ → ℝ := fun v => (1/(v.1:ℝ)^2)*(1/(v.2:ℝ))
  let R := (Icc 1 Q) ×ˢ ((Icc 1 Q).filter Squarefree)
  have recover (n : ℕ) : (e n).1^2 * (e n).2 = n := (h n).1
  have inj : Function.Injective e := by
    intro n m he
    exact (recover n).symm.trans ((congrArg (fun v : ℕ × ℕ => v.1^2*v.2) he).trans (recover m))
  have sub : (Icc 1 Q).image e ⊆ R := by
    intro v hv
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hv
    obtain ⟨hn1,hnQ⟩ := mem_Icc.mp hn
    have hp : 0 < n := by omega
    have hb : b n ∣ n := ⟨b n * d n, by rw [← mul_assoc, ← sq, (h n).1]⟩
    have hd : d n ∣ n := ⟨(b n)^2, by rw [mul_comm, (h n).1]⟩
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hb hp,
      (Nat.le_of_dvd hp hb).trans hnQ⟩, mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.pos_of_dvd_of_pos hd hp, (Nat.le_of_dvd hp hd).trans hnQ⟩, (h n).2⟩⟩
  calc
    _ ≤ ∑ v ∈ R, W v := by
      refine sum_le_sum_of_injOn e inj.injOn sub ?_ ?_
      · intro n _
        have eq : ((e n).1:ℝ)^2 * ((e n).2:ℝ) = n := by exact_mod_cast recover n
        unfold W
        rw [div_mul_div_comm, one_mul, eq]
      · intro v _ _
        unfold W
        positivity
    _ = _ := by
      unfold R W D
      rw [sum_product, sum_mul]
      simp only [mul_sum]

theorem log_le {Q : ℕ} (hQ : 1 ≤ Q) :
    Real.log ((Q:ℝ)+1) ≤ 2*D Q := by
  have hl := log_add_one_le_harmonic Q
  rw [harmonic_eq_sum_Icc] at hl
  simp only [Nat.cast_add, Nat.cast_one, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hl
  have h := rectangle Q
  simp only [one_div] at h
  refine hl.trans (h.trans (mul_le_mul_of_nonneg_right ?_ (le_trans (by norm_num) (one_le hQ))))
  simpa only [one_div] using (squares hQ).trans (sub_le_self _ (by positivity))

theorem bounds {Q : ℕ} (hQ : 1 ≤ Q) :
    1 ≤ D Q ∧ Real.log ((Q:ℝ)+1) ≤ 2*D Q :=
  ⟨one_le hQ, log_le hQ⟩

#print axioms one_le
#print axioms squares
#print axioms rectangle
#print axioms log_le
#print axioms bounds
end DOTS.Whidden.Dyadic.SquarefreeSum
