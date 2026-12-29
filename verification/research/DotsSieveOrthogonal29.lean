import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/- Elementary squarefree divisor orthogonality over the reals. -/
noncomputable section
namespace DOTS.Whidden.Dyadic.Sieve
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem divisor_cancel (n : ℕ) :
    (∑ k ∈ n.divisors, (μ k : ℝ)) = if n = 1 then 1 else 0 := by
  have h : (∑ k ∈ n.divisors, μ k) = if n = 1 then (1 : ℤ) else 0 := by
    rw [← coe_mul_zeta_apply,moebius_mul_coe_zeta,ArithmeticFunction.one_apply]
  simpa only [Int.cast_sum,Int.cast_ite,Int.cast_one,Int.cast_zero] using
    congrArg (fun a : ℤ => (a : ℝ)) h

/-- The upper divisibility transform of the Möbius row of a squarefree integer. -/
theorem upper_row {d : ℕ} (hd : Squarefree d) (i : ℕ) :
    (∑ r ∈ d.divisors, if i ∣ r then (μ r : ℝ) else 0) =
      if i = d then (μ d : ℝ) else 0 := by
  by_cases hi : i ∣ d
  · obtain ⟨m,rfl⟩ := hi
    have hp : 0 < i := Nat.pos_of_dvd_of_pos (dvd_mul_right i m) (Nat.pos_of_ne_zero hd.ne_zero)
    have hm : m ≠ 0 := fun h => hd.ne_zero (by rw [h,mul_zero])
    have bij : (∑ k ∈ m.divisors, (μ i : ℝ) * (μ k : ℝ)) =
        ∑ r ∈ (i*m).divisors with i ∣ r, (μ r : ℝ) := by
      refine sum_bij (fun k _ => i*k) ?_ ?_ ?_ ?_
      · intro k hk
        exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨Nat.mul_dvd_mul_left i (Nat.dvd_of_mem_divisors hk),hd.ne_zero⟩,dvd_mul_right i k⟩
      · intro k _ l _ h
        exact Nat.eq_of_mul_eq_mul_left hp h
      · intro r hr
        obtain ⟨hr,hir⟩ := mem_filter.mp hr
        obtain ⟨k,rfl⟩ := hir
        exact ⟨k,Nat.mem_divisors.mpr
          ⟨(Nat.mul_dvd_mul_iff_left hp).mp (Nat.dvd_of_mem_divisors hr),hm⟩,rfl⟩
      · intro k hk
        have hs : Squarefree (i*k) :=
          hd.squarefree_of_dvd (Nat.mul_dvd_mul_left i (Nat.dvd_of_mem_divisors hk))
        rw [isMultiplicative_moebius.map_mul_of_coprime (Nat.coprime_of_squarefree_mul hs),
          Int.cast_mul]
    rw [← sum_filter,← bij,← mul_sum,divisor_cancel]
    by_cases he : m = 1
    · subst m
      simp
    · have hne : i ≠ i*m := by
        intro h
        exact he (Nat.eq_of_mul_eq_mul_left hp (by rw [mul_one]; exact h.symm))
      simp [he,hne]
  · have hne : i ≠ d := by intro h; subst i; exact hi dvd_rfl
    rw [ite_eq_right hne]
    apply sum_eq_zero
    intro r hr
    exact ite_eq_right (fun hir => hi (hir.trans (Nat.dvd_of_mem_divisors hr)))

theorem gcd_row {d : ℕ} (hd : Squarefree d) (s : ℕ) :
    (∑ r ∈ d.divisors, (μ r : ℝ) * (Nat.gcd r s : ℝ)) =
      (μ d : ℝ) * (if d ∣ s then (d.totient : ℝ) else 0) := by
  let a : ℕ → ℝ := fun i => if i ∣ s then (i.totient : ℝ) else 0
  have ex (r : ℕ) (hr : r ∈ d.divisors) :
      (Nat.gcd r s : ℝ) = ∑ i ∈ d.divisors, if i ∣ r then a i else 0 := by
    have dvd : Nat.gcd r s ∣ d := (Nat.gcd_dvd_left r s).trans (Nat.dvd_of_mem_divisors hr)
    have hf : d.divisors.filter (fun i => i ∣ Nat.gcd r s) = (Nat.gcd r s).divisors :=
      Nat.divisors_filter_dvd_of_dvd hd.ne_zero dvd
    have ht := congrArg (fun n : ℕ => (n : ℝ)) (Nat.sum_totient (Nat.gcd r s))
    simp only [Nat.cast_sum] at ht
    rw [← ht,← hf,sum_filter]
    apply sum_congr rfl
    intro i _
    simp only [Nat.dvd_gcd_iff,a]
    by_cases hi : i ∣ r <;> simp [hi]
  calc
    _ = ∑ r ∈ d.divisors, ∑ i ∈ d.divisors,
          (if i ∣ r then (μ r : ℝ) else 0) * a i := by
      apply sum_congr rfl
      intro r hr
      rw [ex r hr,mul_sum]
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∣ r <;> simp [hi]
    _ = ∑ i ∈ d.divisors, (if i = d then (μ d : ℝ) else 0) * a i := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [← sum_mul,upper_row hd]
    _ = _ := by
      rw [sum_eq_single_of_mem d (Nat.mem_divisors_self d hd.ne_zero)]
      · simp [a]
      · intro i _ hi
        simp [hi]

theorem orthogonal {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) :
    (∑ r ∈ d.divisors, ∑ s ∈ e.divisors,
      (μ r : ℝ) * (μ s : ℝ) * (Nat.gcd r s : ℝ)) =
      if d = e then (d.totient : ℝ) else 0 := by
  calc
    _ = ∑ s ∈ e.divisors, (if d ∣ s then (μ s : ℝ) else 0) *
          ((μ d : ℝ) * (d.totient : ℝ)) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      calc
        _ = (μ s : ℝ) * ∑ r ∈ d.divisors, (μ r : ℝ) * (Nat.gcd r s : ℝ) := by
          rw [mul_sum]
          exact sum_congr rfl fun _ _ => by ring
        _ = _ := by
          rw [gcd_row hd]
          by_cases h : d ∣ s <;> simp [h]
    _ = _ := by
      rw [← sum_mul,upper_row he]
      by_cases h : d = e
      · subst e
        have hμ : (μ d : ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hd
        simp only [ite_true]
        rw [← mul_assoc,← pow_two,hμ,one_mul]
      · simp [h]

#print axioms divisor_cancel
#print axioms upper_row
#print axioms gcd_row
#print axioms orthogonal
end DOTS.Whidden.Dyadic.Sieve
end

