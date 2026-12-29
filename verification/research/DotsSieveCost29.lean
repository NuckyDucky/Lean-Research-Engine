import DotsSieveBudget29

noncomputable section
namespace DOTS.Whidden.Dyadic.SieveCost
open Finset Real

theorem log_cost {T A : ℝ} (ht : 0 < T) (ha : T^2 ≤ A) : T*log A ≤ 2*A := by
  have hp : 0 < A := lt_of_lt_of_le (by positivity) ha
  have h := Real.log_le_sub_one_of_pos (div_pos hp ht)
  rw [Real.log_div hp.ne' ht.ne'] at h
  have hd := mul_le_mul_of_nonneg_left h ht.le
  rw [mul_sub T (A/T), mul_div_cancel₀ _ ht.ne'] at hd
  linarith only [hd, ha, ht, mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos ht) ht.le]

theorem local_mass {Q M N : ℕ} (hq : 1 ≤ Q) (hm : Q ≤ M)
    (hp : M+N ≤ (Q+1)^4) :
    (∑ p ∈ Ioc M (M+N) with p.Prime, log (p:ℝ)) ≤
      8*(N:ℝ) + 4*(Q:ℝ)^2*log ((Q:ℝ)+1) := by
  let S := (Ioc M (M+N)).filter Nat.Prime
  let H := SquarefreeSum.D Q
  have hh : 1 ≤ H := SquarefreeSum.one_le hq
  have hb : (S.card:ℝ)*H^2 ≤ (N:ℝ)*H + ((Q:ℝ)*H)^2 :=
    Sieve.budget M N Q hq hm
  have hc : ((S.card:ℝ)-(Q:ℝ)^2)*H ≤ N := by
    apply (mul_le_mul_iff_left₀ (by linarith : 0 < H)).mp
    linarith only [hb]
  have hl : ((S.card:ℝ)-(Q:ℝ)^2)*log ((Q:ℝ)+1) ≤ 2*(N:ℝ) := by
    rcases le_total 0 ((S.card:ℝ)-(Q:ℝ)^2) with h | h
    · have hlog : log ((Q:ℝ)+1) ≤ 2*H := SquarefreeSum.log_le hq
      linarith only [hc, mul_le_mul_of_nonneg_left hlog h]
    · exact (mul_nonpos_of_nonpos_of_nonneg h
        (log_nonneg (by simp))).trans (by positivity)
  have hs : (∑ p ∈ S, log (p:ℝ)) ≤ ∑ _p ∈ S, 4*log ((Q:ℝ)+1) := by
    refine sum_le_sum fun p h => ?_
    obtain ⟨hm',hpr⟩ := mem_filter.mp h
    have hle : (p:ℝ) ≤ ((Q:ℝ)+1)^4 := by
      exact_mod_cast (mem_Ioc.mp hm').2.trans hp
    have hlog := Real.log_le_log (by exact_mod_cast hpr.pos : (0:ℝ) < p) hle
    rw [Real.log_pow] at hlog
    norm_num at hlog
    exact hlog
  rw [sum_const, nsmul_eq_mul] at hs
  change (∑ p ∈ S, log (p:ℝ)) ≤ _
  linarith only [hs,hl]

theorem mass_cost {Q M N : ℕ} (hq : 1 ≤ Q) (hm : Q ≤ M)
    (hp : M+N ≤ (Q+1)^4) (hlen : (Q+1)^3 ≤ 3*N)
    {T : ℝ} (ht : 0 < T) (ha : T^2 ≤ (Q:ℝ)+1) :
    (∑ p ∈ Ioc M (M+N) with p.Prime, log (p:ℝ)) ≤ (8+24/T)*(N:ℝ) := by
  have hg : ((Q:ℝ)+1)^3 ≤ 3*(N:ℝ) := by exact_mod_cast hlen
  have hu : (Q:ℝ)^2*((Q:ℝ)+1) ≤ 3*(N:ℝ) := by
    linarith only [hg, sq_nonneg (Q:ℝ), show (0:ℝ) ≤ Q by positivity]
  have he := mul_le_mul_of_nonneg_left (log_cost ht ha) (sq_nonneg (Q:ℝ))
  apply (mul_le_mul_iff_right₀ ht).mp
  rw [← mul_assoc, mul_add, mul_div_cancel₀ _ ht.ne']
  linarith only [hu, he, mul_le_mul_of_nonneg_left (local_mass hq hm hp) ht.le]

theorem quartic {n k : ℕ} (hn : 8 ≤ n) (hk : 1 ≤ k) (hk' : k ≤ 4)
    {T : ℝ} (ht : 0 < T) (ha : T^2 ≤ 2*((n:ℝ)+1)) :
    (∑ p ∈ Ioc (k*n^4) (k*(n+1)^4) with p.Prime, log (p:ℝ)) ≤
      (8+24/T)*((k*(n+1)^4-k*n^4 : ℕ) : ℝ) := by
  let Q := 2*n+1
  have he : k*n^4 ≤ k*(n+1)^4 :=
    Nat.mul_le_mul_left k (Nat.pow_le_pow_left (Nat.le_succ n) 4)
  have hm : Q ≤ k*n^4 := by
    have hh : n^2 ≤ n^4 := Nat.pow_le_pow_right (by omega) (by decide)
    have hh' := Nat.mul_le_mul_right (n^4) hk
    unfold Q
    nlinarith
  have hp : k*(n+1)^4 ≤ (Q+1)^4 := by
    unfold Q
    have := Nat.mul_le_mul_right ((n+1)^4) hk'
    linarith only [this, Nat.zero_le ((n+1)^4)]
  have hg : (Q+1)^3 + 3*n^4 ≤ 3*(n+1)^4 := by
    unfold Q
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
    linarith only [Nat.zero_le r, Nat.zero_le (r^2), Nat.zero_le (r^3)]
  have hl : (Q+1)^3 ≤ 3*(k*(n+1)^4-k*n^4) := by
    have h := Nat.mul_le_mul_left k hg
    have h' := Nat.mul_le_mul_right ((Q+1)^3) hk
    have : (Q+1)^3 + 3*(k*n^4) ≤ 3*(k*(n+1)^4) := by linarith only [h,h']
    omega
  have hu : T^2 ≤ (Q:ℝ)+1 := by unfold Q; push_cast; linarith only [ha]
  have hq : 1 ≤ Q := by unfold Q; omega
  have hp' : k*n^4 + (k*(n+1)^4-k*n^4) ≤ (Q+1)^4 := by
    rw [Nat.add_sub_of_le he]
    exact hp
  have h := mass_cost hq hm hp' hl ht hu
  rw [Nat.add_sub_of_le he] at h
  exact h

theorem quartic14 {n k : ℕ} (hn : 8 ≤ n) (hk : 1 ≤ k) (hk' : k ≤ 4) :
    (∑ p ∈ Ioc (k*n^4) (k*(n+1)^4) with p.Prime, log (p:ℝ)) ≤
      14*((k*(n+1)^4-k*n^4 : ℕ) : ℝ) := by
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
  have h := quartic hn hk hk' (T := 4) (by norm_num) (by linarith)
  rw [show (8:ℝ)+24/4 = 14 by norm_num] at h
  exact h

#print axioms log_cost
#print axioms local_mass
#print axioms mass_cost
#print axioms quartic
#print axioms quartic14
end DOTS.Whidden.Dyadic.SieveCost
end
