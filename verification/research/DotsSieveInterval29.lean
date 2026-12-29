import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Correlation of two divisibility probes on an arbitrary translated interval. -/
noncomputable section
namespace DOTS.Whidden.Dyadic.Sieve
open Finset

def probe (r k : ℕ) : ℝ := if r ∣ k then (r : ℝ) else 0

theorem probe_mul (r s k : ℕ) :
    probe r k * probe s k = if Nat.lcm r s ∣ k then (r : ℝ)*s else 0 := by
  by_cases h : r ∣ k <;> by_cases g : s ∣ k <;>
    simp [probe,Nat.lcm_dvd_iff,h,g]

theorem probe_prefix (T r s : ℕ) :
    (∑ k ∈ Ioc 0 T, probe r k * probe s k) =
      ((T / Nat.lcm r s : ℕ) : ℝ) * ((r : ℝ)*s) := by
  have e : ((Ioc 0 T).filter fun k => Nat.lcm r s ∣ k) =
      ((range T.succ).filter fun k => k ≠ 0 ∧ Nat.lcm r s ∣ k) := by
    ext k
    simp only [mem_filter,mem_Ioc,mem_range,Nat.lt_succ_iff]
    exact ⟨fun h => ⟨h.1.2,ne_of_gt h.1.1,h.2⟩,
      fun h => ⟨⟨Nat.pos_of_ne_zero h.2.1,h.1⟩,h.2.2⟩⟩
  simp_rw [probe_mul]
  rw [← sum_filter,sum_const,nsmul_eq_mul,e,Nat.card_multiples']

theorem probe_exact (M N r s : ℕ) :
    (∑ k ∈ Ioc M (M+N), probe r k * probe s k) =
      ((((M+N) / Nat.lcm r s : ℕ) : ℝ) - ((M / Nat.lcm r s : ℕ) : ℝ)) *
        ((r : ℝ)*s) := by
  have dis : Disjoint (Ioc 0 M) (Ioc M (M+N)) := by
    apply disjoint_left.mpr
    intro k hk hl
    exact (not_lt_of_ge (mem_Ioc.mp hk).2) (mem_Ioc.mp hl).1
  have u : Ioc 0 M ∪ Ioc M (M+N) = Ioc 0 (M+N) := by
    ext k
    simp only [mem_union,mem_Ioc]
    omega
  have h := sum_union (f := fun k => probe r k * probe s k) dis
  rw [u,probe_prefix,probe_prefix] at h
  rw [sub_mul]
  linarith only [h]

theorem probe_interval (M N : ℕ) {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    |(∑ k ∈ Ioc M (M+N), probe r k * probe s k) - (N : ℝ) * (Nat.gcd r s : ℝ)| ≤
      (r : ℝ) * s := by
  let L := Nat.lcm r s
  have pos : 0 < L := Nat.lcm_pos hr hs
  have factor : (r : ℝ) * s = (Nat.gcd r s : ℝ) * (L : ℝ) := by
    exact_mod_cast (Nat.gcd_mul_lcm r s).symm
  have rem (T : ℕ) :
      (L : ℝ) * ((T / L : ℕ) : ℝ) + ((T % L : ℕ) : ℝ) = T := by
    exact_mod_cast Nat.div_add_mod T L
  have err : |((((M+N)/L : ℕ) : ℝ) - ((M/L : ℕ) : ℝ)) * L - (N : ℝ)| ≤ (L : ℝ) := by
    have h := rem (M+N)
    rw [Nat.cast_add] at h
    have up (T : ℕ) : ((T % L : ℕ) : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (Nat.mod_lt T pos).le
    have low (T : ℕ) : (0 : ℝ) ≤ ((T % L : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith only [h,rem M,up M,up (M+N),
      low M,low (M+N)]
  rw [probe_exact, factor]
  have g : (0 : ℝ) ≤ (Nat.gcd r s : ℝ) := Nat.cast_nonneg _
  calc
    _ = |(Nat.gcd r s : ℝ) *
        (((((M+N)/L : ℕ) : ℝ) - ((M/L : ℕ) : ℝ)) * L - (N : ℝ))| := by
      congr 1
      unfold L
      ring
    _ ≤ _ := by
      rw [abs_mul,abs_of_nonneg g]
      exact mul_le_mul_of_nonneg_left err g

#print axioms probe_mul
#print axioms probe_prefix
#print axioms probe_exact
#print axioms probe_interval
end DOTS.Whidden.Dyadic.Sieve
end
