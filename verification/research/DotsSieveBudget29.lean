import DotsSieveFinish29
import DotsSieveCorrelation29
import Mathlib.Tactic.Ring

/-! Sum the normalized pair estimates over the squarefree indices. -/
noncomputable section
namespace DOTS.Whidden.Dyadic.Sieve
open Finset

theorem normalized_corr (M N : ℕ) {Q d e : ℕ}
    (hd : d ∈ (Icc 1 Q).filter Squarefree)
    (he : e ∈ (Icc 1 Q).filter Squarefree) :
    (∑ k ∈ Ioc M (M+N), (signal d k / d) * (signal e k / e)) ≤
      (if e = d then (N:ℝ) * (1 / (d:ℝ)) else 0) + (SquarefreeSum.D Q)^2 := by
  have dp : 0 < (d:ℝ) := by
    exact_mod_cast (show 0 < d from (mem_Icc.mp (mem_filter.mp hd).1).1)
  have ep : 0 < (e:ℝ) := by
    exact_mod_cast (show 0 < e from (mem_Icc.mp (mem_filter.mp he).1).1)
  simp only [div_mul_div_comm, ← Finset.sum_div]
  apply (div_le_iff₀ (mul_pos dp ep)).mpr
  refine (corr M N hd he).trans ?_
  by_cases h : e = d
  · subst e
    rw [if_pos rfl, if_pos rfl]
    have ht : (d.totient:ℝ) ≤ (d:ℝ) := by exact_mod_cast Nat.totient_le d
    refine (add_le_add (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg N)) le_rfl).trans ?_
    exact le_of_eq (by field_simp <;> ring)
  · rw [if_neg (Ne.symm h), if_neg h]
    exact le_of_eq (by ring)

theorem budget : SieveFinish.Budget := by
  intro M N Q _ hQM
  let I := (Icc 1 Q).filter Squarefree
  let K := Ioc M (M+N)
  let H := SquarefreeSum.D Q
  let a : ℕ → ℕ → ℝ := fun d k => signal d k / d
  have hi : (I.card:ℝ) ≤ (Q:ℝ) := by
    have h : I.card ≤ Q := by
      simpa [Nat.card_Icc] using (card_filter_le (Icc 1 Q) Squarefree)
    exact_mod_cast h
  change (((K.filter Nat.Prime).card:ℝ)*H^2) ≤ (N:ℝ)*H + ((Q:ℝ)*H)^2
  calc
    _ = ∑ _p ∈ K.filter Nat.Prime, H^2 := by rw [sum_const, nsmul_eq_mul]
    _ = ∑ p ∈ K.filter Nat.Prime, (∑ d ∈ I, a d p)^2 := by
      refine sum_congr rfl ?_
      intro p hp
      obtain ⟨hk, hp'⟩ := mem_filter.mp hp
      have hlt := lt_of_le_of_lt hQM (mem_Ioc.mp hk).1
      have hh : H = ∑ d ∈ I, a d p := by
        change (∑ d ∈ I, (1:ℝ)/d) = _
        refine sum_congr rfl ?_
        intro d hd
        simp only [a, signal_prime hd hp' hlt]
      rw [hh]
    _ ≤ ∑ p ∈ K, (∑ d ∈ I, a d p)^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; exact sq_nonneg _)
    _ = ∑ d ∈ I, ∑ e ∈ I, ∑ p ∈ K, a d p * a e p := by
      simpa only [pow_two] using expand_pair I I K a a
    _ ≤ ∑ d ∈ I, ∑ e ∈ I,
        ((if e = d then (N:ℝ)*(1/(d:ℝ)) else 0) + H^2) :=
      sum_le_sum fun _ hd => sum_le_sum fun _ he => normalized_corr M N hd he
    _ = ∑ d ∈ I, ((N:ℝ)*(1/(d:ℝ)) + (I.card:ℝ)*H^2) := by
      refine sum_congr rfl ?_
      intro d hd
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      simp [hd]
    _ = (N:ℝ)*H + (I.card:ℝ)^2*H^2 := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      change (N:ℝ)*H + (I.card:ℝ)*((I.card:ℝ)*H^2) = _
      ring
    _ ≤ _ := by
      rw [mul_pow]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2) (sq_nonneg H))

#print axioms normalized_corr
#print axioms budget
end DOTS.Whidden.Dyadic.Sieve
end

