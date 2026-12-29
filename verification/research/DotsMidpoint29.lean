import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! A finite threshold test on unions of closed real intervals. -/
noncomputable section
open scoped Classical
namespace DOTS.Midpoint

abbrev Family := Finset (ℝ × ℝ)

def Covers (H : Family) (x : ℝ) : Prop :=
  ∃ i ∈ H, x ∈ Set.Icc i.1 i.2

def Adj (E : Finset ℝ) (l r : ℝ) : Prop :=
  l ∈ E ∧ r ∈ E ∧ l < r ∧ ∀ z ∈ E, z ≤ l ∨ r ≤ z

def ends (H : Family) : Finset ℝ :=
  H.image Prod.fst ∪ H.image Prod.snd

variable {ι : Type*}

def events (H : Family) (S : Finset ι) (C : ι → Family) : Finset ℝ :=
  ends H ∪ S.biUnion (fun p => ends (C p))

def weight (S : Finset ι) (C : ι → Family) (w : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ p ∈ S.filter (fun p => Covers (C p) x), w p

theorem ends_mem {H : Family} {i : ℝ × ℝ} (hi : i ∈ H) :
    i.1 ∈ ends H ∧ i.2 ∈ ends H :=
  ⟨Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨i,hi,rfl⟩)),
   Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨i,hi,rfl⟩))⟩

/-- At the right endpoint choose the cell to its left. Else use the
cell on the right if the point is itself an event. -/
theorem adjacent_cover {E : Finset ℝ} {a b t : ℝ} (ha : a ∈ E) (hb : b ∈ E)
    (hab : a < b) (ht : t ∈ Set.Icc a b) :
    ∃ l r, Adj E l r ∧ a ≤ l ∧ r ≤ b ∧ t ∈ Set.Icc l r := by
  let L := E.filter (fun x => x ≤ t ∧ x < b)
  let R := E.filter (fun x => t < x ∨ b ≤ x)
  have al : a ∈ L := Finset.mem_filter.mpr ⟨ha,ht.1,hab⟩
  have br : b ∈ R := Finset.mem_filter.mpr ⟨hb,.inr le_rfl⟩
  let l := L.max' ⟨a,al⟩
  let r := R.min' ⟨b,br⟩
  have lm : l ∈ L := Finset.max'_mem L ⟨a,al⟩
  have rm : r ∈ R := Finset.min'_mem R ⟨b,br⟩
  obtain ⟨levent,ltb⟩ := Finset.mem_filter.mp lm
  obtain ⟨revent,rtb⟩ := Finset.mem_filter.mp rm
  have tr : t ≤ r := rtb.elim (fun h => h.le) (fun h => ht.2.trans h)
  have lr : l < r := rtb.elim (fun h => ltb.1.trans_lt h) (fun h => ltb.2.trans_le h)
  refine ⟨l,r,⟨levent,revent,lr,?_⟩,Finset.le_max' L a al,Finset.min'_le R b br,ltb.1,tr⟩
  intro z hz
  by_cases h : z ≤ t ∧ z < b
  · exact .inl (Finset.le_max' L z (Finset.mem_filter.mpr ⟨hz,h⟩))
  · have h' : t < z ∨ b ≤ z := by
      by_cases e : z ≤ t
      · exact .inr (le_of_not_gt (fun e' => h ⟨e,e'⟩))
      · exact .inl (lt_of_not_ge e)
    exact .inr (Finset.min'_le R z (Finset.mem_filter.mpr ⟨hz,h'⟩))

/-- A closed label that covers the midpoint covers both ends as well. -/
theorem covers_cell {E : Finset ℝ} {l r t : ℝ} {B : Family}
    (adj : Adj E l r) (sub : ends B ⊆ E) (ht : t ∈ Set.Icc l r)
    (hm : Covers B ((l+r)/2)) : Covers B t := by
  obtain ⟨i,hi,hm⟩ := hm
  obtain ⟨a,b⟩ := ends_mem hi
  have ml : l < (l+r)/2 := by linarith [adj.2.2.1]
  have mr : (l+r)/2 < r := by linarith [adj.2.2.1]
  have il : i.1 ≤ l :=
    (adj.2.2.2 _ (sub a)).resolve_right (not_le.mpr (hm.1.trans_lt mr))
  have ri : r ≤ i.2 :=
    (adj.2.2.2 _ (sub b)).resolve_left (not_le.mpr (ml.trans_le hm.2))
  exact ⟨i,hi,il.trans ht.1,ht.2.trans ri⟩

theorem weight_mid_le {H : Family} {S : Finset ι} {C : ι → Family} {w : ι → ℝ}
    {l r t : ℝ} (hw : ∀ p ∈ S, 0 ≤ w p) (adj : Adj (events H S C) l r)
    (ht : t ∈ Set.Icc l r) :
    weight S C w ((l+r)/2) ≤ weight S C w t := by
  unfold weight
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨ps,pm⟩ := Finset.mem_filter.mp hp
    have sub : ends (C p) ⊆ events H S C := fun _ h =>
      Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨p,ps,h⟩))
    exact Finset.mem_filter.mpr ⟨ps,covers_cell adj sub ht pm⟩
  · intro p hp _
    exact hw p (Finset.mem_filter.mp hp).1

theorem iff_midpoints (H : Family) (S : Finset ι) (C : ι → Family)
    (w : ι → ℝ) (a : ℝ) (hH : ∀ i ∈ H, i.1 < i.2) (hw : ∀ p ∈ S, 0 ≤ w p) :
    (∀ t, Covers H t → a ≤ weight S C w t) ↔
    ∀ l r, Adj (events H S C) l r → Covers H ((l+r)/2) → a ≤ weight S C w ((l+r)/2) := by
  constructor
  · exact fun h l r _ hm => h _ hm
  intro test t ht
  obtain ⟨i,hi,ti⟩ := ht
  have sub : ends H ⊆ events H S C := fun _ h => Finset.mem_union.mpr (.inl h)
  obtain ⟨u,v⟩ := ends_mem hi
  obtain ⟨l,r,adj,il,ri,tc⟩ := adjacent_cover (sub u) (sub v) (hH i hi) ti
  have hm : Covers H ((l+r)/2) := by
    refine ⟨i,hi,?_,?_⟩ <;> linarith [adj.2.2.1]
  exact (test l r adj hm).trans (weight_mid_le hw adj tc)

#print axioms ends_mem
#print axioms adjacent_cover
#print axioms covers_cell
#print axioms weight_mid_le
#print axioms iff_midpoints
end DOTS.Midpoint
end

