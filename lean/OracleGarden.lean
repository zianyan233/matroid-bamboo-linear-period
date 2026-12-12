import Routing

open Finset
namespace Bamboo
variable {E : Type} [DecidableEq E] [Fintype E] {g : E → ℝ}

/-- A finite convex decomposition is a promise, not an input to the protocol. -/
def Promise (g : E → ℝ) (M : Rank E) : Prop :=
  ∃ I : Type, ∃ _ : Fintype I, ∃ S : I → Finset E, ∃ w : I → ℝ,
    (∀ j, M.Free (S j)) ∧ (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
    ∀ i, g i = ∑ j, if i ∈ S j then w j else 0

omit [Fintype E] in
theorem eligible {M : Rank E} (h : Promise g M) : feasible g M ∧ (∀ i, 0 ≤ g i) := by
  obtain ⟨_,_,S,w,f,p,o,d⟩ := h
  refine ⟨M.from_mix S w f p o d,?_⟩
  intro i
  rw [d i]
  exact sum_nonneg (fun j _ => by split; apply p; exact le_rfl)

def repeatWord {d : ℕ} (p : 0 < d) (V : Board (Fin d) E) : Board ℕ E :=
  fun t => V ⟨t%d,Nat.mod_lt t p⟩

omit [Fintype E] [DecidableEq E] in
theorem recover {d : ℕ} (p : 0 < d) (Y : Board ℕ E) (c : Cycle d Y) :
    repeatWord p (fun i => Y i.val) = Y := by
  funext t
  change Y (t % d) = Y t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases small : t < d
    · rw [Nat.mod_eq_of_lt small]
    have a : d ≤ t := by omega
    rw [Nat.mod_eq_sub_mod a,ih (t-d) (by omega)]
    exact (c (t-d)).symm.trans (by rw [Nat.sub_add_cancel a])

def Safe (g : E → ℝ) {d : ℕ} (p : 0 < d) (M : Rank E) (V : Board (Fin d) E) :=
    M.fits (repeatWord p V) ∧ ∃ C : ℝ, C < 2 ∧ ∀ t i, height (repeatWord p V) g i t ≤ C

/-- One decision tree for every promised rank oracle on the given ground
set with the given growth vector. The output is a finite word of cuts. -/
theorem oracle_garden (g : E → ℝ) :
    ∃ d : ℕ, ∃ p : 0 < d, d ≤ 200 * Fintype.card E + 1 ∧
      Cost (Safe g p) (Promise g) (resource (Fintype.card E)) := by
  classical
  let X : Finset E := univ.filter (fun i => g i = 1)
  have mem (i : E) : i ∈ X ↔ g i = 1 := by simp [X]
  have sumX : ∑ i ∈ X, g i = (X.card : ℝ) := by
    calc
      _ = ∑ _ ∈ X, (1:ℝ) := sum_congr rfl (fun i h => (mem i).mp h)
      _ = _ := by simp
  let S := {i : E // 0 < g i ∧ g i < 1}
  let f : S ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  let N := fun M : Rank E => M.minor X f
  let Q := fun B : Finset S => X ∪ B.map f
  have dis (B : Finset S) : Disjoint X (B.map f) := by
    rw [disjoint_left]
    intro i xi bi
    obtain ⟨a,_,rfl⟩ := mem_map.mp bi
    exact (ne_of_lt a.property.2) ((mem _).mp xi)
  have base (M) (h : Promise g M) (B : Finset S) :
      M.r (Q B) = (N M).r B + X.card := by
    have free : M.r X = X.card := Nat.le_antisymm (M.cap X)
      (Nat.cast_le.mp (sumX ▸ (eligible h).1 X : (X.card:ℝ) ≤ M.r X))
    have l := M.mono (show X ⊆ X ∪ B.map f from subset_union_left)
    unfold Q N Rank.minor; dsimp only; omega
  obtain ⟨p,p0,p1,alg⟩ := linear (g:=fun i => g (f i))
    (fun i => i.property.1) (fun i => i.property.2)
  have n := Fintype.card_le_of_injective f f.injective
  refine ⟨p,p0,by omega,Cost.spare ?_ (resource_le n)⟩
  apply alg.transport (D:=Promise g) (H:=Safe g p0) N Q _ _
    (fun Y (t : Fin p) => Q (Y t.val))
  · intro M h Y covered
    obtain ⟨ind,cy,times⟩ := covered
    obtain ⟨cap,nn⟩ := eligible h
    let Z := fun t => Q (Y t)
    have rz : repeatWord p0 (fun t => Q (Y t.val)) = Z :=
      recover p0 Z (fun t => congrArg Q (cy t))
    unfold Safe; rw [rz]
    refine ⟨?_,?_⟩
    · intro t
      change M.r (Q (Y t)) = (Q (Y t)).card
      rw [base M h,show (N M).r (Y t) = (Y t).card from ind t]
      unfold Q
      rw [card_union_of_disjoint (dis _),card_map,add_comm]
    have served : ∀ i, g i = 0 ∨ ∃ d : ℕ, d*g i < 2 ∧
        ∀ t : ℕ, ∃ j < d, i ∈ Z (t+j) := by
      intro i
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
    choose C small limit using bounded nn served
    rcases isEmpty_or_nonempty E with e | u
    · exact ⟨0,by norm_num,fun _ i => isEmptyElim i⟩
    obtain ⟨i,_,m⟩ := exists_max_image univ C univ_nonempty
    exact ⟨C i,small i,fun t j => (limit j t).trans (m j (mem_univ _))⟩
  · intro M h B
    have k := (eligible h).1 (Q B)
    rw [base M h,Nat.cast_add] at k
    unfold Q at k
    rw [sum_union (dis B),sumX,sum_map] at k
    linarith
  · intro M h B
    unfold Rank.Free
    rw [base M h]
    unfold Q; rw [card_union_of_disjoint (dis B),card_map]; omega

end Bamboo

