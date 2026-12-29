import DotsSquarefree29
import DotsSieveBridge29
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.ByContra

/-! A finite sieve budget implies linear prime log mass at quartic scales. -/
noncomputable section
namespace DOTS.Whidden.Dyadic.SieveFinish
open Finset Real

def Budget : Prop :=
  ∀ M N Q : ℕ, 1 ≤ Q → Q ≤ M →
    let H := SquarefreeSum.D Q
    (((Ioc M (M+N)).filter Nat.Prime).card : ℝ)*H^2 ≤
      (N:ℝ)*H + ((Q:ℝ)*H)^2

theorem card_log {A H n N : ℝ} (hH : 1 ≤ H) (hn : 1 ≤ n)
    (hnN : n^2 ≤ N) (hl : log n ≤ 4*H)
    (hb : A*H^2 ≤ N*H + n*H^2) : A*log n ≤ 5*N := by
  have hp : 0 < H := by linarith
  have ha : (A-n)*H ≤ N := by
    apply (mul_le_mul_iff_left₀ hp).mp
    linarith only [hb]
  have hN : 0 ≤ N := (sq_nonneg n).trans hnN
  have h₁ : (A-n)*log n ≤ 4*N := by
    by_cases h : 0 ≤ A-n
    · linarith only [mul_le_mul_of_nonneg_left hl h,ha]
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (lt_of_not_ge h).le (log_nonneg hn))
        (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (show 0 < n by linarith)) (show 0 ≤ n by linarith)
  linarith only [h₁,h₂,hn,hnN]

theorem prime_mass (budget : Budget) {n M N : ℕ} (hn : 8 ≤ n)
    (hN : n^2 ≤ N) (hM : n ≤ M) (hmax : M+N ≤ n^6) :
    (∑ p ∈ Ioc M (M+N) with p.Prime, log (p:ℝ)) ≤ 30*N := by
  let Q := Nat.sqrt n
  let H := SquarefreeSum.D Q
  let S := (Ioc M (M+N)).filter Nat.Prime
  have hq2 : Q^2 ≤ n := Nat.sqrt_le' n
  have hu : n < (Q+1)^2 := Nat.lt_succ_sqrt' n
  have hq : 1 ≤ Q := by
    by_contra! h
    have hz : Q = 0 := by omega
    rw [hz] at hu
    norm_num at hu
    omega
  have hqm : Q ≤ M := le_trans (by nlinarith : Q ≤ n) hM
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hl : log n ≤ 4*H := by
    have hle : (n:ℝ) ≤ ((Q:ℝ)+1)^2 := by exact_mod_cast hu.le
    have h := Real.log_le_log (by linarith : (0:ℝ) < n) hle
    rw [Real.log_pow] at h
    push_cast at h
    have h' : log ((Q:ℝ)+1) ≤ 2*H := SquarefreeSum.log_le hq
    linarith only [h,h']
  have hc : (S.card : ℝ)*log n ≤ 5*N := by
    refine card_log (H := H) (SquarefreeSum.one_le hq) hn1
      (by exact_mod_cast hN) hl ?_
    have h : (S.card : ℝ)*H^2 ≤ (N:ℝ)*H + ((Q:ℝ)*H)^2 := budget M N Q hq hqm
    rw [mul_pow] at h
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hq2 : (Q:ℝ)^2 ≤ n) (sq_nonneg H)))
  have hs : (∑ p ∈ S, log (p:ℝ)) ≤ ∑ _p ∈ S, 6*log n := by
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hmem, hprime⟩ := mem_filter.mp hp
    have hle : (p:ℝ) ≤ (n:ℝ)^6 := by exact_mod_cast (mem_Ioc.mp hmem).2.trans hmax
    have h := Real.log_le_log (by exact_mod_cast hprime.pos : (0:ℝ) < p) hle
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  rw [sum_const, nsmul_eq_mul] at hs
  change (∑ p ∈ S, log (p:ℝ)) ≤ _
  linarith only [hc,hs]

theorem quartic (budget : Budget) {n k : ℕ} (hn : 8 ≤ n) (hk : 1 ≤ k) (hk' : k ≤ 4) :
    (∑ p ∈ Ioc (k*n^4) (k*(n+1)^4) with p.Prime, log (p:ℝ)) ≤
      30*((k*(n+1)^4-k*n^4 : ℕ) : ℝ) := by
  obtain ⟨ha,hb,hc⟩ := SieveBridge.parameters hn hk hk'
  have he : k*n^4 ≤ k*(n+1)^4 :=
    Nat.mul_le_mul_left k (Nat.pow_le_pow_left (Nat.le_succ n) 4)
  have h := prime_mass budget hn ha hb hc
  rw [Nat.add_sub_of_le he] at h
  exact h

#print axioms card_log
#print axioms prime_mass
#print axioms quartic
end DOTS.Whidden.Dyadic.SieveFinish
