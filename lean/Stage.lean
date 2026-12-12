import Augment
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset
namespace Bamboo
variable {E J : Type} [DecidableEq E] [Fintype E] [Fintype J] [DecidableEq J] [Nonempty J]
    {P : Clock J} {w v : E → ℕ} {X : Board J E} {e : E} {q D : ℕ}

/-- A width left over from doubling may have residue two instead of one. -/
def Small (q x : ℕ) := 0 < x → 0 < x % q ∧ x % q ≤ 2

theorem residues (size : 2*Fintype.card E < q) (step : q ∣ D)
    (good : ∀ i, i ≠ e → Small q (w i)) :
    Untied (insert e (univ.filter (fun i => 0 < w i))) e w D := by
  intro A sub ne ao witness
  have h (i) (u : i ∈ A) : 0 < w i % q ∧ w i % q ≤ 2 := by
    have k : i ≠ e := by rintro rfl; contradiction
    exact good i k (mem_filter.mp ((mem_insert.mp (sub u)).resolve_left k)).2
  have pos : 0 < ∑ i ∈ A, w i % q := sum_pos (fun i u => (h i u).1) ao
  have lim := sum_le_card_nsmul A (fun i => w i % q) 2 (fun i u => (h i u).2)
  rw [smul_eq_mul] at lim
  have z : q ∣ ∑ i ∈ A, w i % q := by
    apply (Nat.dvd_add_iff_left (dvd_mul_right q (∑ i ∈ A, w i / q))).mpr
    rw [mul_sum,← sum_add_distrib]
    simp only [Nat.mod_add_div]
    exact step.trans witness
  have lo := Nat.le_of_dvd pos z
  have ca := card_le_univ A
  omega

namespace Rank
variable (M : Rank E)

def realizable (P : Clock J) (w : E → ℕ) := ∃ X, Sheet P w X ∧ M.fits X

omit [Fintype E] [DecidableEq J] [Nonempty J] in
theorem zero (P : Clock J) : M.realizable P (fun _ => 0) := by
  refine ⟨fun _ => ∅,fun i => ⟨by simp [mass],by simp [Arc]⟩,?_⟩
  intro j; exact Nat.eq_zero_of_le_zero (M.cap ∅)

theorem grow (size : 2*Fintype.card E < q) (step : q ∣ Fintype.card J)
    (old : M.realizable P w) (good : ∀ i, i ≠ e → Small q (w i))
    (short : ∀ i, w i < Fintype.card J)
    (strict : ∀ A : Finset E, e ∈ A → ∑ i ∈ A, w i < Fintype.card J * M.r A) :
    M.realizable P (plus w e) := by
  obtain ⟨X,s,v⟩ := old
  apply M.augment s v short (mem_insert_self _ _) _ (residues size step good) (fun A _ => strict A)
  exact fun j i m => mem_insert_of_mem (mem_filter.mpr
    ⟨mem_univ _,(s i).1 ▸ mass_pos.mpr ⟨j,m⟩⟩)

theorem one_row (size : 2*Fintype.card E < q) (step : q ∣ Fintype.card J)
    (old : M.realizable P w) (good : ∀ i, i ≠ e → Small q (w i))
    (short : ∀ i, v i < Fintype.card J)
    (valid : ∀ A : Finset E, ∑ i ∈ A, v i ≤ Fintype.card J * M.r A)
    (low : ∀ i, w i ≤ v i) :
    M.realizable P (Function.update w e (v e)) := by
  have all (t : ℕ) (lo : w e ≤ t) : t ≤ v e → M.realizable P (Function.update w e t) := by
    induction t, lo using Nat.le_induction with
    | base => simpa using fun _ : w e ≤ v e => old
    | succ t _ ih =>
      intro up
      have d : Function.update w e (t+1) = plus (Function.update w e t) e := by
        funext i; by_cases y : e = i
        · subst i; simp [plus]
        · simp [plus,y,Ne.symm y]
      rw [d]
      have b (i : E) : Function.update w e t i ≤ v i := by
        by_cases y : i=e
        · subst i; simp; omega
        · simpa [y] using low i
      apply M.grow size step (ih (by omega)) (fun i ne => by simpa [ne] using good i ne)
        (fun i => lt_of_le_of_lt (b i) (short i))
      intro A a
      exact lt_of_lt_of_le (sum_lt_sum (fun i _ => b i)
        ⟨e,a,by simp; omega⟩) (valid A)
  exact all _ (low e) le_rfl

/-- Grow all disputed rows at the new scale. The eligibility test in
the inner loop is just matroid independence of one enlarged column. -/
theorem refine_stage (size : 2*Fintype.card E < q) (step : q ∣ Fintype.card J)
    (old : M.realizable P w)
    (g : ∀ i, Small q (w i)) (g' : ∀ i, Small q (v i))
    (short : ∀ i, v i < Fintype.card J)
    (valid : ∀ A : Finset E, ∑ i ∈ A, v i ≤ Fintype.card J * M.r A)
    (low : ∀ i, w i ≤ v i) : M.realizable P v := by
  let f (S : Finset E) (i : E) := if i ∈ S then v i else w i
  have part (S : Finset E) : M.realizable P (f S) := by
    induction S using Finset.induction_on with
    | empty => simpa [f] using old
    | @insert e S _ ih =>
      have eq : f (insert e S) = Function.update (f S) e (v e) := by
        funext i
        by_cases ne : i=e
        · subst i; simp [f]
        · simp [f,ne]
      rw [eq]
      apply M.one_row size step ih _ short valid
      · intro i; unfold f; split; exact le_rfl; apply low
      · intro i _; unfold f; split; apply g'; apply g
  simpa [f] using part univ

theorem pack (P : Clock J) (size : 2*Fintype.card E < q) (step : q ∣ Fintype.card J)
    (g : ∀ i, Small q (v i)) (short : ∀ i, v i < Fintype.card J)
    (valid : ∀ A : Finset E, ∑ i ∈ A, v i ≤ Fintype.card J * M.r A) :
    M.realizable P v :=
  M.refine_stage size step (M.zero P) (fun _ z => False.elim (Nat.lt_irrefl _ z))
    g short valid (fun _ => Nat.zero_le _)

end Rank
end Bamboo

