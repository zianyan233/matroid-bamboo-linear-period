import Slots
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Ring.Nat

open Finset
namespace Bamboo
variable {E J : Type} [DecidableEq E] [Fintype J]
    {P : Clock J} {w : E → ℕ} {X Y : Board J E} {i a e : E} {H : Finset E}

def endpoint (P : Clock J) (X : Board J E) (i : E) (j : J) :=
  i ∈ X (P.prev j) ∧ i ∉ X j

theorem shift_erase (P : Clock J) (X : Board J E) (h : i ∈ H) :
    shift P (H.erase i) (turn P i X) = shift P H X := by
  ext j a
  by_cases f : a=i
  · subst a; simp [shift_mem,turn_mem,h]
  · simp [shift_mem,f,untouched f]

theorem shift_all (P : Clock J) (h : ∀ j, X j ⊆ H) (j : J) :
    shift P H X j = X (P.prev j) := by
  ext i
  rw [shift_mem]
  have := @h j i
  have := @h (P.prev j) i
  tauto

theorem weight (s : Sheet P w X) (H : Finset E) :
    ∑ i ∈ H, w i = ∑ j, (X j ∩ H).card := by
  have z : ∀ i, w i = ∑ j, if i ∈ X j then 1 else 0 := fun i => (s i).1.symm
  simp only [z]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have d : H.filter (· ∈ X j) = X j ∩ H := by ext; simp; tauto
  rw [← sum_filter,d,sum_const,smul_eq_mul,mul_one]

namespace Rank
variable (M : Rank E)
def admissible (P : Clock J) (X : Board J E) (i : E) :=
  ∃ j, endpoint P X i j ∧ M.Free (insert i (X j))

def fits (X : Board J E) := ∀ j, M.Free (X j)

theorem delay (s : Sheet P w X) (ok : M.fits X) (a : M.admissible P X i) :
    M.fits (turn P i X) := by
  obtain ⟨x,⟨u,v⟩,f⟩ := a
  intro j
  unfold turn; split
  · rename_i m
    by_cases b : i ∈ X j
    · rw [insert_eq_of_mem b]; exact ok j
    · rw [← (s i).2 x j u v m b]; exact f
  · exact M.restrict (ok j) (erase_subset _ _)

theorem add_one [DecidableEq J] (s : Sheet P w X) (ok : M.fits X) {j : J}
    (v : e ∉ X j) (u : e ∈ X (P.prev j) ∨ mass X e = 0)
    (f : M.Free (insert e (X j))) :
    ∃ Y, Sheet P (plus w e) Y ∧ M.fits Y := by
  refine ⟨put e j X,s.put v u,?_⟩
  intro t
  by_cases g : j=t
  · subst t; simpa [put] using f
  · simpa [put,g] using ok t

theorem stalled_count [Nonempty J] (s : Sheet P w X) (ok : M.fits X)
    (dest : M.fits (shift P H X))
    (stop : ∀ i ∈ H, ¬ M.admissible P X i) :
    ∃ k, (∀ j, (X j ∩ H).card = k) ∧ ∑ i ∈ H, w i = Fintype.card J*k := by
  have bound (j : J) : (X (P.prev j) ∩ H).card ≤ (X j ∩ H).card := by
    have h : M.Halt (X j) (shift P H X j) := by
      intro i hi
      by_cases a : i ∈ X j
      · rw [insert_eq_of_mem a]
      obtain ⟨b,c⟩ := (shift_mem P j).mp hi |>.resolve_right (fun z => a z.2)
      exact M.block (ok j) (fun f => stop i b ⟨j,⟨c,a⟩,f⟩)
    have q := M.stalled h (ok j) (dest j)
    have dis : Disjoint (X (P.prev j) ∩ H) (X j \ H) :=
      disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 (mem_inter.mp a).2
    rw [shift,card_union_of_disjoint dis] at q
    have z := card_sdiff_add_card_inter (X j) H
    omega
  have eq := (sum_eq_sum_iff_of_le (s:=univ) (fun i _ => bound i)).mp
    (P.prev.sum_comp (fun j => (X j ∩ H).card))
  obtain ⟨a⟩ := ‹Nonempty J›
  have k (j) := P.fixed (f:=fun j => (X j ∩ H).card) (fun i => (eq i (mem_univ _)).symm) j a
  exact ⟨_,k,by rw [weight s]; simp only [k,sum_const,card_univ,smul_eq_mul]⟩

end Rank
end Bamboo

