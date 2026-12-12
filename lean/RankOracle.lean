import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

/-! Finite matroids in the numerical R1--R3 convention. -/
open Finset
namespace Bamboo
variable {E : Type} [DecidableEq E]

structure Rank (E : Type) [DecidableEq E] where
  r : Finset E → ℕ
  cap : ∀ X, r X ≤ X.card
  mono : ∀ {X Y}, X ⊆ Y → r X ≤ r Y
  sub : ∀ X Y, r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y

namespace Rank
variable (M : Rank E) {A B C X Y Z : Finset E} {e : E}

def Free (X : Finset E) := M.r X = X.card
def Flat (X Y : Finset E) := ∀ Z, M.r (X ∪ Z) = M.r (Y ∪ Z)
def Halt (A B : Finset E) := ∀ e ∈ B, M.r (insert e A) = M.r A

theorem unit (A : Finset E) (e : E) : M.r (insert e A) ≤ M.r A + 1 := by
  have s := M.sub A {e}
  have c := M.cap {e}
  rw [union_singleton] at s
  rw [card_singleton] at c
  omega

theorem gain (h : A ⊆ B) : M.r B + A.card ≤ M.r A + B.card := by
  obtain ⟨C, hd, rfl⟩ : ∃ C : Finset E, Disjoint A C ∧ B = A ∪ C :=
    ⟨B \ A,disjoint_sdiff_self_right,(union_sdiff_of_subset h).symm⟩
  clear h
  induction C using Finset.induction_on with
  | empty => simp
  | @insert a C ha ih =>
    have hs : Disjoint A C := hd.mono_right (subset_insert _ _)
    have t := ih hs
    have na : a ∉ A ∪ C := by
      simp [ha,show a ∉ A from fun aa => disjoint_left.mp hd aa (mem_insert_self a C)]
    rw [union_insert,card_insert_of_notMem na]
    have q := M.unit (A ∪ C) a
    omega

theorem restrict (h : M.Free B) (ab : A ⊆ B) : M.Free A := by
  have := M.gain ab
  unfold Free at *
  have := M.cap A
  omega

theorem block (a : M.Free A) (h : ¬ M.Free (insert e A)) :
    M.r (insert e A) = M.r A := by
  have ne : e ∉ A := fun x => h (by rwa [insert_eq_of_mem x])
  have s := M.mono (subset_insert e A)
  have t := M.cap (insert e A)
  unfold Free at *
  rw [card_insert_of_notMem ne] at h t
  omega

theorem inherit (ab : A ⊆ B) (h : M.r (insert e A) = M.r A) :
    M.r (insert e B) = M.r B := by
  have z := M.sub (insert e A) B
  have y := M.mono (show A ⊆ (insert e A) ∩ B from
    subset_inter (subset_insert _ _) ab)
  rw [insert_union,union_eq_right.mpr ab] at z
  have := M.mono (subset_insert e B)
  omega

theorem glued (h : M.r (A ∪ B) = M.r A) (ac : A ⊆ C) : M.r (C ∪ B) = M.r C := by
  have z := M.sub (A ∪ B) C
  have y := M.mono (show A ⊆ (A ∪ B) ∩ C from
    subset_inter subset_union_left ac)
  have a : (A ∪ B) ∪ C = C ∪ B := by ext x; simp; grind
  rw [a] at z
  have := M.mono (show C ⊆ C ∪ B from subset_union_left)
  omega

theorem graft (h : M.Halt A B) : M.r (A ∪ B) = M.r A := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert x B _ ih =>
    have y := ih (fun e hB => h e (mem_insert_of_mem hB))
    rw [union_insert,M.inherit subset_union_left (h x (mem_insert_self _ _)),y]

theorem stalled (h : M.Halt A B) (f : M.Free A) (g : M.Free B) :
    B.card ≤ A.card := by
  have t := M.mono (show B ⊆ A ∪ B from subset_union_right)
  rw [M.graft h,f,g] at t
  exact t

theorem closure (h : M.Halt A B) (f : M.Free A) (g : M.Free B)
    (e : A.card = B.card) : M.Flat A B := by
  have u := M.graft h
  have v : M.r (B ∪ A) = M.r B := by rw [union_comm,u,f,g,e]
  intro X
  have l := M.glued u (show A ⊆ A ∪ X from subset_union_left)
  have r := M.glued v (show B ⊆ B ∪ X from subset_union_left)
  rw [← l,← r]
  congr 1
  ext i; simp; tauto

theorem extend (h : M.Flat A B) (u : M.Free (insert e A))
    (eA : e ∉ A) (eB : e ∉ B) (ab : A.card = B.card) :
    M.Free (insert e B) := by
  have t := h {e}
  simp only [union_singleton] at t
  unfold Free at *
  rw [← t,u,card_insert_of_notMem eB,card_insert_of_notMem eA,ab]

end Rank
end Bamboo

