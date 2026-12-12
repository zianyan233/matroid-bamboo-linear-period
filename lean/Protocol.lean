import Garden

/-! Adaptive independence-query certificates. A batch may be indexed by
any finite public set, and each child must work for every oracle giving
that vector of answers. No rank queries or comparison of hidden oracles. -/
open Finset
namespace Bamboo
variable {E : Type} [DecidableEq E] {Y Z : Type}

abbrev Worlds (E : Type) [DecidableEq E] := Rank E → Prop

def branch {I : Type} (C : Worlds E) (tests : I → Finset E) (reply : I → Prop) : Worlds E :=
  fun M => C M ∧ ∀ i, M.Free (tests i) ↔ reply i

def Part (A C : Worlds E) := ∀ M, A M → C M

inductive Cost (G : Rank E → Y → Prop) : Worlds E → ℕ → Prop where
  | endAt {C : Worlds E} {b : ℕ} (y : Y) (h : ∀ M, C M → G M y) : Cost G C b
  | batch {C : Worlds E} {I : Type} [Fintype I] {b d : ℕ} (q : I → Finset E)
      (budget : Fintype.card I + d ≤ b)
      (next : ∀ a, Cost G (branch C q a) d) : Cost G C b

namespace Cost
variable {A C : Worlds E} {G : Rank E → Y → Prop} {H : Rank E → Z → Prop} {a b c : ℕ}

theorem spare (p : Cost G C a) (h : a ≤ b) : Cost G C b := by
  cases p with
  | endAt y ok => exact endAt y ok
  | batch q v k => exact batch q (v.trans h) k

theorem chain (p : Cost G C a)
    (k : ∀ A, Part A C → ∀ y, (∀ M, A M → G M y) → Cost H A b) :
    Cost H C (a+b) := by
  induction p with
  | endAt y h => exact spare (k _ (fun _ c => c) y h) (Nat.le_add_left _ _)
  | batch q budget _ ih =>
    apply batch q (d:=_ + b) (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right budget _)
    intro v
    apply ih v
    exact fun B h => k B (fun M m => (h M m).1)

theorem extract (p : Cost G C a) (M : Rank E) (m : C M) : ∃ y, G M y := by
  induction p with
  | endAt y ok => exact ⟨y,ok M m⟩
  | batch q _ _ ih => exact ih (fun i => M.Free (q i)) ⟨m,fun _ => Iff.rfl⟩
end Cost

section
variable {J : Type} [Fintype E] [Fintype J] [DecidableEq J]
  {C : Worlds E} {w : E → ℕ} {P : Clock J} {X : Board J E}
  {H : Finset E} {e : E} {b : ℕ}

def Job (P : Clock J) (w : E → ℕ) (M : Rank E) (Y : Board J E) :=
  Sheet P w Y ∧ M.fits Y

def Log (C : Worlds E) (P : Clock J) (w : E → ℕ) (e : E)
    (X : Board J E) (H W : Finset E) (L : ℕ) (T : ℕ → Board J E) : Prop :=
  ∀ M, C M → ∃ h : M.Trail P w e X H, h.W = W ∧ h.L = L ∧ h.run = T ∧
    (w e = 0 → ∀ t ≤ L, ∀ j, ¬ M.Free (insert e (T t j)))

omit [Fintype E] in
theorem finish {j : J} (s : Sheet P w X) (ok : ∀ M, C M → M.fits X)
    (v : e ∉ X j) (u : e ∈ X (P.prev j) ∨ mass X e = 0)
    (yes : ∀ M, C M → M.Free (insert e (X j))) :
    Cost (Job P (plus w e)) C b := by
  apply Cost.endAt (put e j X)
  intro M h
  refine ⟨s.put v u,?_⟩
  intro t
  by_cases g : j=t
  · subst t; simpa [put] using yes M h
  · simpa [put,g] using ok M h t

def unit (E J : Type) [Fintype E] [Fintype J] := Fintype.card E * Fintype.card J

theorem machine (a : e ∈ H) (s : Sheet P w X) (ok : ∀ M, C M → M.fits X)
    (resolve : ∀ A, Part A C → ∀ W L T, Log A P w e X H W L T →
      Cost (Job P (plus w e)) A b) :
    Cost (Job P (plus w e)) C ((H.card+1)*unit E J+b) := by
  classical
  induction H using Finset.strongInductionOn generalizing X C with
  | _ H ih =>
    let q (x : E × J) := insert x.1 (X x.2)
    apply Cost.batch q (d:=H.card*unit E J+b)
      (by rw [Fintype.card_prod,Nat.add_mul,one_mul]; unfold unit; omega)
    intro y
    let A := branch C q y
    have sub : Part A C := fun _ h => h.1
    have f : ∀ M, A M → M.fits X := fun M h => ok M h.1
    have call (M : Rank E) (h : A M) (i : E) (j : J) :
        M.Free (insert i (X j)) ↔ y (i,j) := h.2 (i,j)
    by_cases z : w e = 0 ∧ ∃ j, y (e,j)
    · obtain ⟨g,j,r⟩ := z
      have u := (s e).1.trans g
      exact finish s f (mass_zero u j) (.inr u) (fun M h => (call M h _ _).mpr r)
    by_cases p : ∃ i ∈ H, ∃ j, endpoint P X i j ∧ y (i,j)
    · obtain ⟨i,hi,j,v,r⟩ := p
      by_cases g : e=i
      · subst i
        exact finish s f v.2 (.inl v.1) (fun M h => (call M h _ _).mpr r)
      have d : ∀ M, A M → M.fits (turn P i X) := by
        intro M h
        exact M.delay s (f M h) ⟨j,v,(call M h _ _).mpr r⟩
      have cnt : (H.erase i).card + 1 = H.card := by
        rw [card_erase_of_mem hi]; have := card_pos.mpr ⟨i,hi⟩; omega
      rw [← cnt]
      apply ih _ (erase_ssubset hi) (mem_erase.mpr ⟨g,a⟩) (s.turn i) d
      intro B part W L T lg
      let R : ℕ → Board J E := fun n => Nat.casesOn (motive:=fun _ => Board J E) n X T
      refine resolve B (fun M h => sub M (part M h)) W (L+1) R ?_
      intro M h
      obtain ⟨o,rfl,rfl,rfl,block⟩ := lg M h
      have step (n) : R (n+1) = o.run n := rfl
      have init : R 0 = X := rfl
      refine ⟨⟨o.W,o.sub.trans (erase_subset _ _),o.root,o.L+1,by
        have := o.count; omega,R,init,?_,?_,?_,?_,?_,o.stuck⟩,rfl,rfl,rfl,?_⟩
      · rintro (_|n) g'
        · exact f M (part M h)
        · exact o.ok n (by omega)
      · rintro (_|n) g'
        · exact s
        · exact o.bands n (by omega)
      · rintro x xw (_|n) l t
        · rfl
        exact (o.fixed x xw n (by omega) t).trans (untouched (mem_erase.mp (o.sub xw)).1 P t)
      · rintro (_|n) l t
        · rw [init,step,o.start]; apply turn_near
        exact o.contact n (by omega) t
      · rw [step,o.finish,shift_erase _ _ hi]
      · rintro eq (_|t) l j'
        · exact fun w => z ⟨eq,j',(call M (part M h) _ _).mp w⟩
        exact block eq t (by omega) j'
    · apply Cost.spare (a:=b) _ (Nat.le_add_left _ _)
      refine resolve A sub H 0 (fun _ => X) ?_
      intro M h
      refine ⟨⟨H,Subset.rfl,a,0,zero_add _,fun _ => X,rfl,fun _ _ => f M h,
        fun _ _ => s,fun _ _ _ _ _ => Iff.rfl,fun t k => by omega,rfl,?_⟩,
        rfl,rfl,rfl,?_⟩
      · rintro i m ⟨j,v,r⟩; exact p ⟨i,m,j,v,(call M h _ _).mp r⟩
      · exact fun eq _ _ j r => z ⟨eq,j,(call M h _ _).mp r⟩
end
end Bamboo

