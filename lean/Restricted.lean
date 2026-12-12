import Service

open Finset
namespace Bamboo
variable {E : Type} [DecidableEq E] {A : Type} [DecidableEq A]
namespace Rank
variable (M : Rank E)

def minor (X : Finset E) (f : A ↪ E) : Rank A where
  r Y := M.r (X ∪ Y.map f) - M.r X
  cap Y := by
    have c := M.gain (subset_union_left (s₁:=X) (s₂:=Y.map f))
    have d := card_union_le X (Y.map f)
    rw [card_map] at d
    omega
  mono := by
    intro Y Z s
    exact Nat.sub_le_sub_right (M.mono (union_subset_union_right (map_subset_map.mpr s))) _
  sub Y Z := by
    rw [map_union,map_inter,union_inter_distrib_left,
      show X ∪ (Y.map f ∪ Z.map f) = (X ∪ Y.map f) ∪ (X ∪ Z.map f) by
        simp only [← union_assoc, union_right_comm _ _ X,union_idempotent]]
    have a := M.sub (X ∪ Y.map f) (X ∪ Z.map f)
    have b := M.mono (show X ⊆ X ∪ Y.map f from subset_union_left)
    have c := M.mono (show X ⊆ X ∪ Z.map f from subset_union_left)
    have d := M.mono (subset_inter (show X ⊆ X ∪ Y.map f from subset_union_left)
      (show X ⊆ X ∪ Z.map f from subset_union_left))
    have l := M.mono (show X ⊆ (X ∪ Y.map f) ∪ (X ∪ Z.map f) from
      subset_union_left.trans subset_union_left)
    omega

variable [Fintype E] {g : E → ℝ}

theorem schedule (nn : ∀ i, 0 ≤ g i)
    (cap : ∀ B : Finset E, ∑ i ∈ B, g i ≤ M.r B) :
    ∃ p : ℕ, 0 < p ∧ p ≤ 200 * Fintype.card E + 1 ∧ ∃ Y : Board ℕ E,
      M.fits Y ∧ Cycle p Y ∧ ∀ i, g i = 0 ∨ ∃ d : ℕ, d*g i < 2 ∧
        ∀ t : ℕ, ∃ j < d, i ∈ Y (t+j) := by
  classical
  let X : Finset E := univ.filter (fun i => g i = 1)
  have mem (i : E) : i ∈ X ↔ g i = 1 := by simp [X]
  have sumX : ∑ i ∈ X, g i = (X.card : ℝ) := by
    calc
      _ = ∑ _ ∈ X, (1:ℝ) := sum_congr rfl (fun i h => (mem i).mp h)
      _ = _ := by simp
  have free : M.r X = X.card := Nat.le_antisymm (M.cap X)
    (Nat.cast_le.mp (sumX ▸ cap X : (X.card:ℝ) ≤ M.r X))
  let S := {i : E // 0 < g i ∧ g i < 1}
  let f : S ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  let N := M.minor X f
  have dis (B : Finset S) : Disjoint X (B.map f) := by
    rw [disjoint_left]
    intro i xi bi
    obtain ⟨a,_,rfl⟩ := mem_map.mp bi
    exact (ne_of_lt a.property.2) ((mem _).mp xi)
  have base (B : Finset S) : M.r (X ∪ B.map f) = N.r B + X.card := by
    have h := M.mono (show X ⊆ X ∪ B.map f from subset_union_left)
    unfold N minor; dsimp only; omega
  have rank (B : Finset S) : ∑ i ∈ B, g (f i) ≤ N.r B := by
    have h := cap (X ∪ B.map f)
    rw [sum_union (dis B),sumX,sum_map,base,Nat.cast_add] at h
    linarith
  obtain ⟨p,p0,p1,Y,ind,cy,times⟩ := N.trimmed (g:=fun i => g (f i))
    (fun i => i.property.1) (fun i => i.property.2) rank
  have n := Fintype.card_le_of_injective f f.injective
  refine ⟨p,p0,by omega,fun t => X ∪ (Y t).map f,?_,?_,?_⟩
  · intro j
    change M.r (X ∪ (Y j).map f) = _
    rw [base,show N.r (Y j) = (Y j).card from ind j,
      card_union_of_disjoint (dis _),card_map,add_comm]
  · intro t; dsimp only; rw [cy t]
  · intro i
    rcases (nn i).eq_or_lt with lo | lo
    · exact .inl lo.symm
    right
    have hi := cap {i}
    have x := M.cap {i}
    rw [sum_singleton] at hi
    rw [card_singleton] at x
    have u : g i ≤ 1 := hi.trans (by exact_mod_cast x)
    rcases u.eq_or_lt with eq | more
    · exact ⟨1,by rw [eq]; norm_num,fun t => ⟨0,Nat.zero_lt_one,
         mem_union.mpr (.inl ((mem _).mpr eq))⟩⟩
    let a : S := ⟨i,lo,more⟩
    obtain ⟨d,small,ok⟩ := times a
    refine ⟨d,small,fun t => ?_⟩
    obtain ⟨j,hj,m⟩ := ok t
    exact ⟨j,hj,mem_union.mpr (.inr (mem_map.mpr ⟨a,m,rfl⟩))⟩
end Rank
end Bamboo

