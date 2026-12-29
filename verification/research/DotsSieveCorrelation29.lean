import DotsSieveOrthogonal29
import DotsSieveSignal29

/-! A finite second-moment estimate from counting multiples.
All weights are real and all signals are computed on the original interval. -/
noncomputable section
namespace DOTS.Whidden.Dyadic.Sieve
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
set_option maxHeartbeats 1200000

theorem expand_pair {α β γ : Type*} (I : Finset α) (J : Finset β) (K : Finset γ)
    (a : α → γ → ℝ) (b : β → γ → ℝ) :
    (∑ k ∈ K, (∑ i ∈ I, a i k) * (∑ j ∈ J, b j k)) =
      ∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, a i k * b j k := by
  simp_rw [sum_mul]
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem entry (M N : ℕ) {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    (∑ k ∈ Ioc M (M+N), ((μ r : ℝ) * probe r k) * ((μ s : ℝ) * probe s k)) ≤
      (N:ℝ) * ((μ r : ℝ)*(μ s : ℝ)*(Nat.gcd r s : ℝ)) + (r:ℝ)*s := by
  have hm (t : ℕ) : |(μ t : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := t))
  have hμ : |(μ r : ℝ)*(μ s : ℝ)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (hm r) (hm s) (abs_nonneg _) zero_le_one).trans (by norm_num)
  let U := ∑ k ∈ Ioc M (M+N), probe r k * probe s k
  have h0 : |U - (N:ℝ) * Nat.gcd r s| ≤ (r:ℝ)*s := probe_interval M N hr hs
  have hw : |((μ r : ℝ)*(μ s : ℝ)) * (U - (N:ℝ)*Nat.gcd r s)| ≤ (r:ℝ)*s := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hμ).trans h0
  have e : (∑ k ∈ Ioc M (M+N), ((μ r : ℝ)*probe r k)*((μ s : ℝ)*probe s k)) =
      ((μ r : ℝ)*(μ s : ℝ))*U := by
    unfold U
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [e]
  linarith only [(abs_le.mp hw).2]

theorem corr (M N : ℕ) {Q d e : ℕ} (hd : d ∈ (Icc 1 Q).filter Squarefree)
    (he : e ∈ (Icc 1 Q).filter Squarefree) :
    (∑ k ∈ Ioc M (M+N), signal d k * signal e k) ≤
      (N:ℝ) * (if d = e then (d.totient:ℝ) else 0) +
        ((d:ℝ)*SquarefreeSum.D Q) * ((e:ℝ)*SquarefreeSum.D Q) := by
  unfold signal
  rw [expand_pair]
  have h₁ := (mem_filter.mp hd).2
  have h₂ := (mem_filter.mp he).2
  have herr : (∑ r ∈ d.divisors, (r:ℝ)) * (∑ s ∈ e.divisors, (s:ℝ)) ≤
      ((d:ℝ)*SquarefreeSum.D Q) * ((e:ℝ)*SquarefreeSum.D Q) :=
    mul_le_mul (divisor_cost hd) (divisor_cost he) (by positivity)
      (le_trans (by positivity) (divisor_cost hd))
  calc
    _ ≤ ∑ r ∈ d.divisors, ∑ s ∈ e.divisors,
        ((N:ℝ)*((μ r : ℝ)*(μ s : ℝ)*(Nat.gcd r s : ℝ)) + (r:ℝ)*s) := by
      apply sum_le_sum
      intro r hr
      apply sum_le_sum
      intro s hs
      exact entry M N (Nat.pos_of_mem_divisors hr) (Nat.pos_of_mem_divisors hs)
    _ = (N:ℝ) * (if d = e then (d.totient:ℝ) else 0) +
        (∑ r ∈ d.divisors, (r:ℝ)) * (∑ s ∈ e.divisors, (s:ℝ)) := by
      simp_rw [sum_add_distrib]
      rw [← orthogonal h₁ h₂,mul_sum,sum_mul]
      simp only [mul_sum]
    _ ≤ _ := add_le_add le_rfl herr

#print axioms expand_pair
#print axioms corr
end DOTS.Whidden.Dyadic.Sieve
end
