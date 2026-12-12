import Greedy
open Finset
namespace Bamboo
variable {E J : Type} [DecidableEq E] [Fintype J]
    {P : Clock J} {w : E → ℕ} {X Y : Board J E} {i a e : E} {H W : Finset E}

theorem turn_near (X : Board J E) (i : E) (j : J) (P : Clock J) :
    Near (X j) (turn P i X j) := by
  unfold turn; split
  · by_cases g : i ∈ X j
    · exact Or.inl (insert_eq_of_mem g).symm
    exact Or.inr (Or.inr ⟨i,rfl,g⟩)
  · by_cases g : i ∈ X j
    · exact Or.inr (Or.inl ⟨i,(insert_erase g).symm,notMem_erase _ _⟩)
    exact Or.inl (erase_eq_of_notMem g).symm

namespace Rank
variable (M : Rank E)

structure Trail (P : Clock J) (w : E → ℕ) (e : E) (X : Board J E) (H : Finset E) where
  W : Finset E
  sub : W ⊆ H
  root : e ∈ W
  L : ℕ
  count : L + W.card = H.card
  run : ℕ → Board J E
  start : run 0 = X
  ok : ∀ t ≤ L, M.fits (run t)
  bands : ∀ t ≤ L, Sheet P w (run t)
  fixed : ∀ i ∈ W, ∀ t ≤ L, ∀ j, i ∈ run t j ↔ i ∈ X j
  contact : ∀ t < L, ∀ j, Near (run t j) (run (t+1) j)
  finish : shift P W (run L) = shift P H X
  stuck : ∀ i ∈ W, ¬ M.admissible P (run L) i

def Failure (P : Clock J) (w : E → ℕ) (e : E) :=
  ¬ ∃ Y, Sheet P (plus w e) Y ∧ M.fits Y

theorem trace [DecidableEq J] (h : M.Failure P w e) (a : e ∈ H)
    (s : Sheet P w X) (f : M.fits X) : Nonempty (M.Trail P w e X H) := by
  classical
  induction H using Finset.strongInductionOn generalizing X with
  | _ H ih =>
    by_cases p : ∃ i ∈ H, M.admissible P X i
    · obtain ⟨i,hi,t⟩ := p
      have g : e ≠ i := by
        rintro rfl
        obtain ⟨j,⟨x,y⟩,v⟩ := t
        exact h (M.add_one s f y (Or.inl x) v)
      obtain ⟨q⟩ := ih _ (erase_ssubset hi) (mem_erase.mpr ⟨g,a⟩)
        (s.turn i) (M.delay s f t)
      let run : ℕ → Board J E := fun n => Nat.casesOn (motive:=fun _ => Board J E) n X q.run
      have z : run 0 = X := rfl
      have step (b : ℕ) : run (b+1) = q.run b := rfl
      refine ⟨q.W,q.sub.trans (erase_subset _ _),q.root,q.L+1,?_,run,z,?_,?_,?_,?_,?_,q.stuck⟩
      · have d := q.count
        rw [card_erase_of_mem hi] at d
        have := card_pos.mpr ⟨i,hi⟩
        omega
      · rintro (_|b) k
        · exact f
        exact q.ok b (by omega)
      · rintro (_|b) k
        · exact s
        exact q.bands b (by omega)
      · rintro x xw (_|b) k j
        · rfl
        exact (q.fixed x xw b (by omega) j).trans (untouched (mem_erase.mp (q.sub xw)).1 P j)
      · rintro (_|b) k j
        · rw [z,step,q.start]; exact turn_near X i j P
        exact q.contact b (by omega) j
      · rw [step,q.finish,shift_erase _ _ hi]
    · exact ⟨H,Subset.rfl,a,0,zero_add _,fun _ => X,rfl,fun _ _ => f,
        fun _ _ => s,fun _ _ _ _ _ => Iff.rfl,fun t k => by omega,
        rfl,fun i m t => p ⟨i,m,t⟩⟩

end Rank
end Bamboo

