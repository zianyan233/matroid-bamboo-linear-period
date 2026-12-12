import Trail
open Finset
namespace Bamboo
variable {E J : Type} [DecidableEq E] [Fintype J]
    {P : Clock J} {w : E → ℕ} {X Y : Board J E} {i a e : E} {H W : Finset E}

theorem Near.remove (H : Finset E) {S T : Finset E} (h : Near S T) : Near (S \ H) (T \ H) := by
  have up {T : Finset E} {i : E} (n : i ∉ T) : Near ((insert i T) \ H) (T \ H) := by
    by_cases z : i ∈ H
    · left; ext; simp; grind
    · exact Or.inr (Or.inl ⟨i,by ext; simp; grind,by simp [n]⟩)
  rcases h with rfl|⟨i,rfl,u⟩|⟨i,rfl,u⟩
  · exact Or.inl rfl
  · exact up u
  · exact (up u).flip

def fixed (X : Board J E) (W : Finset E) : Board J E := fun j => X j ∩ W

namespace Rank
variable {M : Rank E}

namespace Trail
variable (q : M.Trail P w e X H)

def outside (t : ℕ) (j : J) := q.run t j \ q.W
def inner : Board J E := Bamboo.fixed X q.W

theorem first (t : ℕ) (ht : t ≤ q.L) (j : J) :
    box P q.inner q.outside 0 t j = q.run t j := by
  change (X j ∩ q.W) ∪ (q.run t j \ q.W) = q.run t j
  ext i
  by_cases m : i ∈ q.W
  · simp [m,q.fixed i m t ht j]
  · simp [m]

theorem movie (s : Sheet P w X) (short : ∀ i, w i < Fintype.card J)
    (all : ∀ j, X j ⊆ H) :
    Movie P q.W q.outside q.L := by
  refine ⟨fun t l j => (q.contact t l j).remove _,?_,?_,?_⟩
  · intro j
    have tgt := (congrFun q.finish j).trans (shift_all P all j)
    unfold outside
    rw [q.start,← tgt]
    ext i; simp [shift_mem]; tauto
  · intro i
    obtain ⟨j,hj⟩ := vacant ((s i).1.trans_lt (short i))
    exact ⟨j,by simp [outside,q.start,hj]⟩
  · exact fun _ _ => fun _ => disjoint_sdiff_self_right

theorem rolled (h : ℕ) {t : ℕ} (ht : t ≤ q.L) :
    Sheet P w (box P q.inner q.outside h t) := by
  intro i
  by_cases a : i ∈ q.W
  · let f : J ≃ J := Equiv.ofBijective (P.prev^[h]) (P.prev.bijective.iterate h)
    have ap (j) : f j = P.prev^[h] j := rfl
    apply rotate_band (q.bands 0 (Nat.zero_le _)) f
    · intro j
      rw [ap,ap,← Function.iterate_succ_apply,Function.iterate_succ_apply']
    intro j
    simp [box,roll,inner,Bamboo.fixed,outside,a,q.start,ap]
  · apply copy_band (q.bands _ ht)
    intro j
    simp [box,roll,inner,Bamboo.fixed,outside,a]

theorem unroll (h : ℕ) (t : ℕ) :
    shift P q.W (box P q.inner q.outside h t) = box P q.inner q.outside (h+1) t := by
  ext j i
  by_cases x : i ∈ q.W <;>
    simp [shift_mem,box,roll,inner,Bamboo.fixed,outside,x,Function.iterate_succ_apply]

theorem witness {h t : ℕ} (es : M.Escape P q.inner q.outside q.L h t) :
    ∃ i ∈ q.W, M.admissible P (box P q.inner q.outside h t) i := by
  obtain ⟨_,_,_,_,j,i,x,n,g⟩ := es
  have w := (mem_inter.mp x).2
  refine ⟨i,w,j,⟨?_,?_⟩,g⟩
  · apply mem_union_left
    rwa [roll,Function.iterate_succ_apply] at x
  · exact fun z => n ((mem_union.mp z).resolve_right fun d => (mem_sdiff.mp d).2 w)

end Trail
end Rank
end Bamboo

