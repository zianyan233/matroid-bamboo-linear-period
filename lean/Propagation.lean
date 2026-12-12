import RankOracle
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset
namespace Bamboo
variable {E J : Type} [DecidableEq E]

/-- A distinct contact changes an outside column by at most one element. -/
def Near (X Y : Finset E) : Prop := X = Y ∨
    (∃ i, X = insert i Y ∧ i ∉ Y) ∨ (∃ i, Y = insert i X ∧ i ∉ X)

theorem Near.flip {X Y : Finset E} (h : Near X Y) : Near Y X := by
  unfold Near at *; grind

/-- Columns, in chronological order with 'prev' going one day back. -/
structure Clock (J : Type) [Fintype J] where
  prev : J ≃ J
  full : ∀ i j, ∃ t, t < Fintype.card J ∧ prev^[t] i = j

variable [Fintype J]
theorem Clock.fixed {β : Sort*} {f : J → β} (P : Clock J)
    (eq : ∀ j, f j = f (P.prev j)) (j i : J) : f j = f i := by
  obtain ⟨t,ht,rfl⟩ := P.full j i
  clear ht
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply']; exact ih.trans (eq _)

namespace Rank
variable (M : Rank E) {A B C W X Y Z : Finset E} {e : E}

theorem rank_switch (h : M.Flat (A ∪ X) (B ∪ X))
    (g : M.Free (B ∪ X)) (same : A.card = B.card)
    (d : Disjoint A Y) (k : Disjoint B Y) (near : Near X Y)
    (l : M.Free (A ∪ Y)) : M.Free (B ∪ Y) := by
  rcases near with rfl|⟨i,rfl,_⟩|⟨i,rfl,ni⟩
  · exact g
  · exact M.restrict g (union_subset_union_right (subset_insert _ _))
  have xa : i ∉ A := fun a => disjoint_left.mp d a (mem_insert_self i X)
  have xb : i ∉ B := fun a => disjoint_left.mp k a (mem_insert_self i X)
  rw [union_insert] at l ⊢
  refine M.extend h l (by simp [xa,ni]) (by simp [xb,ni]) ?_
  rw [card_union_of_disjoint (d.mono_right (subset_insert _ _)),
    card_union_of_disjoint (k.mono_right (subset_insert _ _)), same]

def Null (W Z : Finset E) : Prop := M.r (W ∪ Z) < M.r W + Z.card

/-- A minimal dependent witness in the contraction by W. -/
def Fragile (W C : Finset E) : Prop :=
  M.Null W C ∧ ∀ i ∈ C, M.r (W ∪ C) = M.r (W ∪ C.erase i)

theorem fragile (h : M.Null W Z) : ∃ C ⊆ Z, M.Fragile W C := by
  classical
  let F := Z.powerset.filter (M.Null W)
  have hz : Z ∈ F := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h⟩
  obtain ⟨C,hc,mi⟩ := exists_min_image F card ⟨Z,hz⟩
  obtain ⟨u,v⟩ := mem_filter.mp hc
  refine ⟨C,mem_powerset.mp u,v,?_⟩
  intro i hi
  have p := M.mono (show W ∪ C.erase i ⊆ W ∪ C from
    union_subset_union_right (erase_subset i C))
  by_contra ne
  apply not_lt_of_ge (mi (C.erase i) ?_) (card_erase_lt_of_mem hi)
  refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp u)),?_⟩
  unfold Null at *
  rw [card_erase_of_mem hi]
  omega

theorem persists (w : M.Fragile W C) (cx : C ⊆ X)
    (h : Near X Y) {k : ℕ} (a : M.r (W ∪ X) = k + X.card)
    (b : M.r (W ∪ Y) = k + Y.card) : C ⊆ Y := by
  rcases h with rfl|⟨i,rfl,ni⟩|⟨i,rfl,_⟩
  · exact cx
  · by_cases e : i ∈ C
    · have eq : M.r (insert i (W ∪ C.erase i)) = M.r (W ∪ C.erase i) := by
        rw [← union_insert,insert_erase e,w.2 i e]
      have sub : C.erase i ⊆ Y := by
        intro a ha
        obtain ⟨n,y⟩ := mem_erase.mp ha
        exact (mem_insert.mp (cx y)).resolve_left n
      have t := M.inherit (show W ∪ C.erase i ⊆ W ∪ Y from union_subset_union_right sub) eq
      rw [union_insert,card_insert_of_notMem ni,t,b] at a
      omega
    · exact fun j hj => (mem_insert.mp (cx hj)).resolve_left (by rintro rfl; contradiction)
  · exact cx.trans (subset_insert _ _)

/-- Constant contraction defect on the entire outside movie is impossible.
The rank on each outside column must be additive over W. -/
theorem no_defect [Nonempty J] (P : Clock J)
    (O : ℕ → J → Finset E) (L k : ℕ)
    (near : ∀ t < L, ∀ j, Near (O t j) (O (t+1) j))
    (wrap : ∀ j, O L j = O 0 (P.prev j))
    (gap : ∀ i : E, ∃ j, i ∉ O 0 j)
    (chart : ∀ t ≤ L, ∀ j, M.r (W ∪ O t j) = k + (O t j).card) :
    M.r W ≤ k := by
  by_contra! e
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨C,h,m⟩ := M.fragile (show M.Null W (O 0 j) from by
    unfold Null; rw [chart 0 (Nat.zero_le _)]; omega)
  have advance : ∀ x, C ⊆ O 0 x → C ⊆ O 0 (P.prev x) := by
    intro x hx
    rw [← wrap]
    have reach : ∀ s ≤ L, C ⊆ O s x := by
      intro s hs
      induction s with
      | zero => exact hx
      | succ s ih =>
        exact M.persists m (ih (by omega)) (near s hs x)
          (chart s (by omega) x) (chart _ hs x)
    exact reach L le_rfl
  have empty : C = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨y,ny⟩ := gap i
    obtain ⟨t,ht,rfl⟩ := P.full j y
    clear ht
    apply ny
    clear ny
    have r : C ⊆ O 0 (P.prev^[t] j) := by
      induction t with
      | zero => exact h
      | succ a ih => rw [Function.iterate_succ_apply']; exact advance _ ih
    exact r hi
  have c := m.1
  simp [Null,empty] at c

end Rank
end Bamboo

