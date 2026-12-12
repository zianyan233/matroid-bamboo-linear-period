import Rescue

open Finset
namespace Bamboo
variable {E J : Type} [DecidableEq E] [Fintype E] [Fintype J] [DecidableEq J] [Nonempty J]
  {C : Worlds E} {w v : E → ℕ} {P : Clock J}
  {e : E} {q b : ℕ}

theorem up_one (size : 2*Fintype.card E < q) (step : q ∣ Fintype.card J)
    (old : Cost (Job P w) C b) (good : ∀ i, i ≠ e → Small q (w i))
    (short : ∀ i, w i < Fintype.card J)
    (strict : ∀ M, C M → ∀ A : Finset E, e ∈ A → ∑ i ∈ A, w i < Fintype.card J * M.r A) :
    Cost (Job P (plus w e)) C (b+oneCost E J) := by
  apply old.chain
  intro A part X h
  by_cases z : ∃ M, A M
  · obtain ⟨M,m⟩ := z
    have s := (h M m).1
    apply probe s (fun N n => (h N n).2) short (mem_insert_self _ _) _
      (residues size step good) (fun N n B _ => strict N (part N n) B)
    exact fun j i p => mem_insert_of_mem (mem_filter.mpr
      ⟨mem_univ _,(s i).1 ▸ mass_pos.mpr ⟨j,p⟩⟩)
  · exact Cost.endAt X (fun M m => False.elim (z ⟨M,m⟩))

theorem up_row (size : 2*Fintype.card E < q) (step : q ∣ Fintype.card J)
    (old : Cost (Job P w) C b) (good : ∀ i, i ≠ e → Small q (w i))
    (short : ∀ i, v i < Fintype.card J)
    (valid : ∀ M, C M → ∀ A : Finset E, ∑ i ∈ A, v i ≤ Fintype.card J * M.r A)
    (low : ∀ i, w i ≤ v i) :
    Cost (Job P (Function.update w e (v e))) C (b + Fintype.card J * oneCost E J) := by
  have all (t : ℕ) (lo : w e ≤ t) : t ≤ v e →
      Cost (Job P (Function.update w e t)) C (b + t*oneCost E J) := by
    induction t, lo using Nat.le_induction with
    | base => intro; simpa using (old.spare (Nat.le_add_right b (w e*oneCost E J)))
    | succ t _ ih =>
      intro up
      have d : Function.update w e (t+1) = plus (Function.update w e t) e := by
        funext i; by_cases y : e = i
        · subst i; simp [plus]
        · simp [plus,y,Ne.symm y]
      rw [d,Nat.succ_mul,← Nat.add_assoc]
      have lim (i : E) : Function.update w e t i ≤ v i := by
        by_cases y : i=e
        · subst i; simp; omega
        · simpa [y] using low i
      apply up_one size step (ih (by omega)) (fun i ne => by simpa [ne] using good i ne)
        (fun i => lt_of_le_of_lt (lim i) (short i))
      intro M m A a
      exact lt_of_lt_of_le (sum_lt_sum (fun i _ => lim i)
        ⟨e,a,by simp; omega⟩) (valid M m A)
  exact (all _ (low e) le_rfl).spare (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (short e).le) _)

def Work (m D : ℕ) :=
  m * (D * ((m+1)*(m*D) + (D*((m+1)*(D*(m+2))) + (m+1)*(m*D))))

theorem up_all (P : Clock J) (size : 2*Fintype.card E < q) (step : q ∣ Fintype.card J)
    (g : ∀ i, Small q (v i)) (short : ∀ i, v i < Fintype.card J)
    (valid : ∀ M, C M → ∀ A : Finset E, ∑ i ∈ A, v i ≤ Fintype.card J * M.r A) :
    Cost (Job P v) C (Work (Fintype.card E) (Fintype.card J)) := by
  let f (S : Finset E) (i : E) := if i ∈ S then v i else 0
  have part (S : Finset E) : Cost (Job P (f S)) C (S.card * (Fintype.card J * oneCost E J)) := by
    induction S using Finset.induction_on with
    | empty =>
      apply Cost.endAt (fun _ => ∅)
      exact fun M _ => ⟨fun i => ⟨by simp [mass,f],by simp [Arc]⟩,
        fun _ => Nat.eq_zero_of_le_zero (M.cap ∅)⟩
    | @insert e S he ih =>
      have eq : f (insert e S) = Function.update (f S) e (v e) := by
        funext i
        by_cases ne : i=e
        · subst i; simp [f]
        · simp [f,ne]
      rw [eq,card_insert_of_notMem he,Nat.add_mul,one_mul]
      apply up_row size step ih _ short valid
      · intro i; unfold f; split; exact le_rfl; apply Nat.zero_le
      · intro i _; unfold f; split; apply g; exact fun h => False.elim (Nat.lt_irrefl _ h)
  simpa only [f,mem_univ,if_true,card_univ,Work,oneCost,InnerCost,unit] using part univ

theorem work_le {m n D L : ℕ} (h : m ≤ n) (k : D ≤ L) :
    Work m D ≤ Work n L := by
  unfold Work
  repeat' first | exact h | exact k | exact le_rfl | apply Nat.mul_le_mul | apply Nat.add_le_add
end Bamboo

