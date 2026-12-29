import DotsSquarefree29
import DotsSieveInterval29
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! Normalization of the finite divisor probes. -/
noncomputable section
namespace DOTS.Whidden.Dyadic.Sieve
open Finset

def signal (d k : ℕ) : ℝ :=
  ∑ r ∈ d.divisors, (ArithmeticFunction.moebius r : ℝ) * probe r k

theorem divisor_normalize (d : ℕ) :
    (∑ r ∈ d.divisors, (r : ℝ)) = (d : ℝ) * ∑ r ∈ d.divisors, (1 : ℝ)/r := by
  rw [← Nat.sum_div_divisors d (fun r => (r : ℝ)), mul_sum]
  apply sum_congr rfl
  intro r hr
  rw [Nat.cast_div_charZero (Nat.mem_divisors.mp hr).1, ← mul_div_assoc, mul_one]

theorem divisor_subset {d Q : ℕ} (hd : d ∈ (Icc 1 Q).filter Squarefree) :
    d.divisors ⊆ (Icc 1 Q).filter Squarefree := by
  obtain ⟨h,sq⟩ := mem_filter.mp hd
  intro r hr
  have dvd := (Nat.mem_divisors.mp hr).1
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hr,
    (Nat.le_of_dvd (mem_Icc.mp h).1 dvd).trans (mem_Icc.mp h).2⟩,sq.squarefree_of_dvd dvd⟩

theorem divisor_cost {d Q : ℕ} (hd : d ∈ (Icc 1 Q).filter Squarefree) :
    (∑ r ∈ d.divisors, (r : ℝ)) ≤ (d : ℝ) * SquarefreeSum.D Q := by
  rw [divisor_normalize, SquarefreeSum.D]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (divisor_subset hd) (by intros; positivity))
    (Nat.cast_nonneg d)

theorem signal_prime {d Q p : ℕ} (hd : d ∈ (Icc 1 Q).filter Squarefree)
    (hp : p.Prime) (hlt : Q < p) : signal d p = 1 := by
  have hd' := mem_Icc.mp (mem_filter.mp hd).1
  have h1 : 1 ∈ d.divisors := Nat.one_mem_divisors.mpr (by omega)
  rw [signal, sum_eq_single_of_mem 1 h1]
  · simp [probe, ArithmeticFunction.moebius_apply_one]
  intro r hr hn
  have le := (mem_Icc.mp (mem_filter.mp (divisor_subset hd hr)).1).2
  have h : ¬ r ∣ p := by
    intro dv
    have e := ((Nat.dvd_prime hp).mp dv).resolve_left hn
    omega
  simp [probe,h]

#print axioms divisor_normalize
#print axioms divisor_subset
#print axioms divisor_cost
#print axioms signal_prime
end DOTS.Whidden.Dyadic.Sieve
end
