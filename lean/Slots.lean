import Sweep
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator

open Finset
namespace Bamboo
variable {E J : Type} [DecidableEq E] [Fintype J]
abbrev Board (J E : Type) := J → Finset E

def mass (X : Board J E) (i : E) := ∑ j, if i ∈ X j then 1 else 0

def Arc (P : Clock J) (X : Board J E) (i : E) :=
  ∀ x y, i ∈ X (P.prev x) → i ∉ X x → i ∈ X (P.prev y) → i ∉ X y → x = y

def Sheet (P : Clock J) (w : E → ℕ) (X : Board J E) :=
  ∀ i, mass X i = w i ∧ Arc P X i

def turn (P : Clock J) (i : E) (X : Board J E) (j : J) :=
  if i ∈ X (P.prev j) then insert i (X j) else (X j).erase i

def shift (P : Clock J) (H : Finset E) (X : Board J E) (j : J) :=
  (X (P.prev j) ∩ H) ∪ (X j \ H)

def put [DecidableEq J] (e : E) (z : J) (X : Board J E) (j : J) :=
  if z=j then insert e (X j) else X j

def plus (w : E → ℕ) (e : E) (i : E) := if e=i then w i + 1 else w i

variable {P : Clock J} {w : E → ℕ} {X Y : Board J E} {i a e : E} {H : Finset E}

theorem mass_pos : 0 < mass X i ↔ ∃ j, i ∈ X j := by
  rw [mass,Finset.sum_pos_iff_of_nonneg (by intros; omega)]
  simp
  apply exists_congr
  intro j
  split <;> simp_all

theorem mass_zero (z : mass X i = 0) (j : J) : i ∉ X j := by
  intro u
  exact Nat.lt_irrefl _ (z ▸ (mass_pos.mpr ⟨j,u⟩) : 0 < 0)

theorem vacant (h : mass X i < Fintype.card J) : ∃ j, i ∉ X j := by
  by_contra! e
  simp [mass,e] at h

theorem edge (p : 0 < mass X i) (h : mass X i < Fintype.card J) (P : Clock J) :
    ∃ j, i ∈ X (P.prev j) ∧ i ∉ X j := by
  obtain ⟨x,u⟩ := mass_pos.mp p
  obtain ⟨y,v⟩ := vacant h
  obtain ⟨n,l,rfl⟩ := P.full y x
  by_contra! e
  clear l
  induction n with
  | zero => exact v u
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at u
    exact ih (e _ u)

theorem turn_mem (P : Clock J) (j : J) :
    i ∈ turn P i X j ↔ i ∈ X (P.prev j) := by
  unfold turn; split <;> simp_all

theorem untouched (n : a ≠ i) (P : Clock J) (j : J) :
    a ∈ turn P i X j ↔ a ∈ X j := by
  unfold turn; split <;> simp [n]

theorem shift_mem (P : Clock J) (j : J) :
    i ∈ shift P H X j ↔ (i ∈ H ∧ i ∈ X (P.prev j)) ∨ (i ∉ H ∧ i ∈ X j) := by
  simp [shift]; tauto

theorem copy_band (h : Sheet P w X) (f : ∀ j, i ∈ Y j ↔ i ∈ X j) :
    mass Y i = w i ∧ Arc P Y i := by
  simp only [mass,Arc,f]
  exact h i

theorem rotate_band (h : Sheet P w X) (v : J ≃ J)
    (comm : ∀ j, v (P.prev j) = P.prev (v j)) (f : ∀ j, i ∈ Y j ↔ i ∈ X (v j)) :
    mass Y i = w i ∧ Arc P Y i := by
  constructor
  · unfold mass
    simp only [f]
    exact (v.sum_comp (fun j => if i ∈ X j then 1 else 0)).trans (h i).1
  · intro x y a b c d
    simp only [f,comm] at a b c d
    exact v.injective ((h i).2 _ _ a b c d)

theorem Sheet.turn (h : Sheet P w X) (i : E) : Sheet P w (Bamboo.turn P i X) := by
  intro a
  by_cases e : a=i
  · subst a; exact rotate_band h P.prev (fun _ => rfl) (turn_mem P)
  · exact copy_band h (untouched e P)

theorem Sheet.put [DecidableEq J] (h : Sheet P w X) {z : J} (b : e ∉ X z)
    (a : e ∈ X (P.prev z) ∨ mass X e = 0) :
    Sheet P (plus w e) (Bamboo.put e z X) := by
  intro i
  by_cases ei : e=i
  · subst i
    have mem (j : J) : e ∈ Bamboo.put e z X j ↔ z=j ∨ e ∈ X j := by
      unfold Bamboo.put; split <;> simp_all
    simp only [plus,if_true]
    constructor
    · rw [← (h e).1,mass,mass]
      have paper : ∀ j, (if e ∈ Bamboo.put e z X j then 1 else 0) =
          (if e ∈ X j then 1 else 0) + (if z=j then 1 else 0) := by
        intro j
        by_cases c : z=j
        · subst j; simp [mem,b]
        · simp [mem,c]
      simp only [paper,sum_add_distrib]
      congr 1
      rw [sum_eq_single z (fun y _ ne => if_neg (Ne.symm ne)) (by simp), if_pos rfl]
    · have last (x : J) (u : e ∈ Bamboo.put e z X (P.prev x)) (v : e ∉ Bamboo.put e z X x) :
          z = P.prev x := by
        rcases (mem _).mp u with d|d
        · exact d
        rcases a with g|g
        · have p := (h e).2 z x g b d (fun m => v ((mem x).mpr (Or.inr m)))
          exact False.elim (v ((mem x).mpr (Or.inl p)))
        · exact False.elim (mass_zero g _ d)
      intro x y u v l t
      exact P.prev.injective ((last _ u v).symm.trans (last _ l t))
  · rw [plus,if_neg ei]
    exact copy_band h (fun j => by unfold Bamboo.put; split <;> simp [Ne.symm ei])

end Bamboo

