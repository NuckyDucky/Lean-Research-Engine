import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Conditional interval estimates for the two positive quartic-grid hinges.
The one-class sieve is an explicit input throughout. -/
noncomputable section
namespace DOTS.Whidden.Dyadic.SieveBridge
open Finset Real

/-- The q = 1 specialization, with totient(1)/1 simplified. -/
def OneClass : Prop :=
  ∀ (M N Q : ℕ) (S : Finset ℕ), 1 ≤ Q → S ⊆ Ioc M (M+N) →
    (∀ p : ℕ, p.Prime → p ≤ Q → ¬ p ∣ 1 → ∃ c : ℕ, ∀ r ∈ S, ¬ r ≡ c [MOD p]) →
    (S.card : ℝ) * log Q ≤ (Q : ℝ)^2 + 2 * π * N

theorem prime_mass (sieve : OneClass) {n M N : ℕ} (hn : 8 ≤ n)
    (hN : n^2 ≤ N) (hM : n ≤ M) (hmax : M+N ≤ n^6) :
    (∑ p ∈ Ioc M (M+N) with p.Prime, log (p:ℝ)) ≤ 6*(1+2*π)*N := by
  let S := (Ioc M (M+N)).filter Nat.Prime
  have hS : S ⊆ Ioc M (M+N) := filter_subset _ _
  have hcard : (S.card : ℝ) * log n ≤ (n:ℝ)^2 + 2*π*N := by
    refine sieve M N n S (by omega) hS ?_
    intro p hp hpn _
    refine ⟨0, ?_⟩
    intro r hr he
    have hrp := (mem_filter.mp hr).2
    have hpr := (Nat.prime_dvd_prime_iff_eq hp hrp).mp (Nat.modEq_zero_iff_dvd.mp he)
    have hmr := (mem_Ioc.mp (hS hr)).1
    omega
  have hsum : (∑ p ∈ S, log (p:ℝ)) ≤ ∑ _p ∈ S, 6*log n := by
    refine sum_le_sum fun p hp => ?_
    have hpos : 0 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
    have hle : (p:ℝ) ≤ (n:ℝ)^6 := by
      exact_mod_cast ((mem_Ioc.mp (hS hp)).2.trans hmax)
    have h := Real.log_le_log hpos hle
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  rw [sum_const, nsmul_eq_mul] at hsum
  have hn2 : (n:ℝ)^2 ≤ N := by exact_mod_cast hN
  change (∑ p ∈ S, log (p:ℝ)) ≤ _
  linarith only [hsum,hcard,hn2]

theorem parameters {n k : ℕ} (hn : 8 ≤ n) (hk : 1 ≤ k) (hk' : k ≤ 4) :
    let M := k*n^4
    let N := k*(n+1)^4 - M
    n^2 ≤ N ∧ n ≤ M ∧ M+N ≤ n^6 := by
  have hgap : n^2 + n^4 ≤ (n+1)^4 := by
    nlinarith only [Nat.zero_le n, Nat.zero_le (n^2), Nat.zero_le (n^3)]
  have he : k*n^4 + n^2 ≤ k*(n+1)^4 := by
    have h := Nat.mul_le_mul_left k hgap
    rw [Nat.mul_add] at h
    have hs := Nat.mul_le_mul_right (n^2) hk
    omega
  have htop : k*(n+1)^4 ≤ n^6 := by
    calc
      _ ≤ 4*(2*n)^4 := Nat.mul_le_mul hk' (Nat.pow_le_pow_left (by omega) 4)
      _ = 64*n^4 := by ring
      _ ≤ n^2*n^4 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = n^6 := by ring
  have hh : n ≤ n^4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 1 ≤ 4)
  have hmul := Nat.mul_le_mul_right (n^4) hk
  dsimp only
  omega

theorem quartic (sieve : OneClass) {n k : ℕ} (hn : 8 ≤ n) (hk : 1 ≤ k) (hk' : k ≤ 4) :
    (∑ p ∈ Ioc (k*n^4) (k*(n+1)^4) with p.Prime, log (p:ℝ)) ≤
      6*(1+2*π)*((k*(n+1)^4-k*n^4 : ℕ) : ℝ) := by
  obtain ⟨ha,hb,hc⟩ := parameters hn hk hk'
  have he : k*n^4 ≤ k*(n+1)^4 :=
    Nat.mul_le_mul_left k (Nat.pow_le_pow_left (Nat.le_succ n) 4)
  have h := prime_mass sieve hn ha hb hc
  rw [Nat.add_sub_of_le he] at h
  exact h

#print axioms prime_mass
#print axioms parameters
#print axioms quartic
end DOTS.Whidden.Dyadic.SieveBridge
