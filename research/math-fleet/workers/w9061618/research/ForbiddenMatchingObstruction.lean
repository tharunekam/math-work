import ForbiddenDifferenceDeletion
import Mathlib.Data.Finset.Lattice.Fold

/-! Exact sharpness of the one-deletion-per-difference bound for Sidon blocks.
Each prescribed positive difference can be realized on a separate conflict pair.
All newer cross-block differences exceed the entire forbidden set. -/

namespace DenseSidon.Blocks

open DenseSidon.Greedy

private def avoids (D R : Finset ℕ) : Prop :=
  ∀ t ∈ D, ¬positiveDifference (fun z => z ∈ R) t

private theorem zero_not_difference (Q : Finset ℕ) : 0 ∉ differenceSet Q := by
  intro h
  obtain ⟨a,b,_,_,ab,eq⟩ := (mem_differenceSet Q 0).mp h
  omega

/-- Append a singleton (`d=0`) or a fresh two-point block. An independent set
can use at most one appended point. No other small differences are introduced. -/
private theorem matching_step (D Q : Finset ℕ) (d : ℕ)
    (qs : Sidon (fun z => z ∈ Q)) (unused : d ∉ differenceSet Q)
    (wanted : d=0 ∨ d∈D) :
    ∃ U : Finset ℕ, Sidon (fun z => z ∈ U) ∧
      U.card = Q.card + (if d=0 then 1 else 2) ∧
      (∀ t ∈ D, t ∈ differenceSet U → t ∈ differenceSet Q ∨ t=d) ∧
      ∀ R ⊆ U, avoids D R → ∃ T ⊆ Q, avoids D T ∧ R.card ≤ T.card+1 := by
  classical
  let L := Q ∪ D ∪ {d}
  let H := L.sup id
  have bound {z : ℕ} (hz : z ∈ L) : z ≤ H := Finset.le_sup (f := id) hz
  have qbound {z : ℕ} (hz : z ∈ Q) : z ≤ H :=
    bound (Finset.mem_union_left _ (Finset.mem_union_left _ hz))
  have dbound {z : ℕ} (hz : z ∈ D) : z ≤ H :=
    bound (Finset.mem_union_left _ (Finset.mem_union_right _ hz))
  have dh : d ≤ H := bound (Finset.mem_union_right _ (Finset.mem_singleton_self d))
  let x := 4*(H+1)
  let B : Finset ℕ := {x,x+d}
  have xp : x = 4*(H+1) := rfl
  have split {a : ℕ} : a∈B ↔ a=x ∨ a=x+d := by simp [B]
  have bs : Sidon (fun z => z∈B) := by
    intro a b c e ha hb hc he eq
    rcases split.mp ha with rfl|rfl <;> rcases split.mp hb with rfl|rfl <;>
      rcases split.mp hc with rfl|rfl <;> rcases split.mp he with rfl|rfl <;> omega
  have only {t : ℕ} (hit : positiveDifference (fun z => z∈B) t) : t=d := by
    obtain ⟨a,b,ha,hb,ab,eq⟩ := hit
    rcases split.mp ha with rfl|rfl <;> rcases split.mp hb with rfl|rfl <;> omega
  have bounds {z : ℕ} (hz : z∈B) : x≤z ∧ z≤x+d := by
    rcases split.mp hz with rfl|rfl <;> omega
  have ds : Disjoint Q B := Finset.disjoint_left.mpr (by
    intro z hz hb
    have := qbound hz
    have := (bounds hb).1
    omega)
  have cardB : B.card = if d=0 then 1 else 2 := by
    by_cases zero : d=0
    · simp [B,zero]
    · rw [if_neg zero]
      exact Finset.card_pair_eq_two_iff.mpr (by omega)
  refine ⟨Q ∪ B, ?_, (Finset.card_union_of_disjoint ds).trans (congrArg (Q.card + ·) cardB), ?_, ?_⟩
  · have joined := sidon_union_of_separated_sum_bands (lo := 0) (hi := H)
      (lo' := x) (hi' := x+d) qs bs (fun _ h => ⟨Nat.zero_le _,qbound h⟩)
      (fun _ h => bounds h) (by omega) (by omega) (by
        intro t older newer
        exact unused ((only newer) ▸ (mem_differenceSet Q t).mpr older))
    simpa only [Finset.mem_union] using joined
  · intro t ht h
    obtain ⟨a,b,ha,hb,ab,eq⟩ := (mem_differenceSet _ _).mp h
    have th := dbound ht
    rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hb with hb|hb
    · exact Or.inl ((mem_differenceSet Q t).mpr ⟨a,b,ha,hb,ab,eq⟩)
    · have := qbound ha
      have := (bounds hb).1
      omega
    · have := (bounds ha).1
      have := qbound hb
      omega
    · exact Or.inr (only ⟨a,b,ha,hb,ab,eq⟩)
  · intro R sub good
    let T := R ∩ Q
    have hT : T ⊆ Q := Finset.inter_subset_right
    have hR : T ⊆ R := Finset.inter_subset_left
    have gT : avoids D T := by
      rintro t ht ⟨a,b,ha,hb,ab,eq⟩
      exact good t ht ⟨a,b,hR ha,hR hb,ab,eq⟩
    have collapse (h₁ : x∈R) (h₂ : x+d∈R) : x=x+d := by
      by_cases zd : d=0
      · simp [zd]
      · exact (good d (wanted.resolve_left zd) ⟨x,x+d,h₁,h₂,by omega,by omega⟩).elim
    have one : (R ∩ B).card ≤ 1 := Finset.card_le_one_iff.mpr (by
      intro a b ha hb
      obtain ⟨ar,ab⟩ := Finset.mem_inter.mp ha
      obtain ⟨br,bb⟩ := Finset.mem_inter.mp hb
      rcases split.mp ab with ea|ea <;> rcases split.mp bb with eb|eb
      · exact ea.trans eb.symm
      · exact ea.trans ((collapse (ea ▸ ar) (eb ▸ br)).trans eb.symm)
      · exact ea.trans ((collapse (eb ▸ br) (ea ▸ ar)).symm.trans eb.symm)
      · exact ea.trans eb.symm)
    have cover : R ⊆ T ∪ (R ∩ B) := by
      intro z hz
      rcases Finset.mem_union.mp (sub hz) with h|h
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz,h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz,h⟩)
    have first := Finset.card_le_card cover
    have second := Finset.card_union_le T (R ∩ B)
    exact ⟨T,hT,gT,by omega⟩

private def Built (D S : Finset ℕ) (k : ℕ) : Prop :=
  ∃ Q : Finset ℕ, Sidon (fun z => z∈Q) ∧ Q.card=2*S.card+k ∧
    (∀ t ∈ D, t ∈ differenceSet Q → t ∈ S) ∧
    ∀ R ⊆ Q, avoids D R → R.card ≤ S.card+k

private theorem empty_matching (D : Finset ℕ) (pos : ∀t∈D, 0<t) (k : ℕ) :
    Built D ∅ k := by
  induction k with
  | zero =>
    refine ⟨∅, ?_, by simp, ?_, ?_⟩
    · intro a b c d ha
      simp at ha
    · intro t ht hit
      obtain ⟨a,b,ha,_,_,_⟩ := (mem_differenceSet _ _).mp hit
      simp at ha
    · intro R sub _
      simpa using Finset.card_le_card sub
  | succ k ih =>
    obtain ⟨Q,qs,qc,old,cap⟩ := ih
    obtain ⟨U,us,uc,trace,drop⟩ := matching_step D Q 0 qs (zero_not_difference Q) (Or.inl rfl)
    refine ⟨U,us,by simpa [qc] using uc, ?_, ?_⟩
    · intro t ht hit
      rcases trace t ht hit with prior|zero
      · exact old t ht prior
      · have := pos t ht
        omega
    · intro R sub safe
      obtain ⟨T,subT,gT,count⟩ := drop R sub safe
      have := cap T subT gT
      omega

/-- Any finite positive forbidden set admits a Sidon block with exactly one
necessary deletion per forbidden difference, for every amount of padding. -/
theorem sharp_forbidden_difference_matching (D : Finset ℕ) (pos : ∀t∈D, 0<t) (k : ℕ) :
    ∃ Q : Finset ℕ, Sidon (fun z => z∈Q) ∧ Q.card=2*D.card+k ∧
      (∀ R ⊆ Q, (∀t∈D, ¬positiveDifference (fun z => z∈R) t) → R.card≤D.card+k) ∧
      ∃ R ⊆ Q, (∀t∈D, ¬positiveDifference (fun z => z∈R) t) ∧ R.card=D.card+k := by
  classical
  have build (S : Finset ℕ) : S ⊆ D → Built D S k := by
    induction S using Finset.induction_on with
    | empty => exact fun _ => empty_matching D pos k
    | @insert d S fresh ih =>
      intro sub
      have hD := sub (Finset.mem_insert_self d S)
      have nonzero : d≠0 := Nat.ne_of_gt (pos d hD)
      obtain ⟨Q,qs,qc,old,cap⟩ := ih (by intro z hz; exact sub (Finset.mem_insert_of_mem hz))
      have free : d ∉ differenceSet Q := fun hit => fresh (old d hD hit)
      obtain ⟨U,us,uc,trace,drop⟩ := matching_step D Q d qs free (Or.inr hD)
      have size := Finset.card_insert_of_notMem fresh
      refine ⟨U,us, ?_, ?_, ?_⟩
      · rw [if_neg nonzero] at uc
        omega
      · intro t ht hit
        rcases trace t ht hit with prior|same
        · exact Finset.mem_insert_of_mem (old t ht prior)
        · exact Finset.mem_insert.mpr (Or.inl same)
      · intro R subR safe
        obtain ⟨T,subT,gT,count⟩ := drop R subR safe
        have := cap T subT gT
        omega
  obtain ⟨Q,qs,size,_,cap⟩ := build D (by intro z hz; exact hz)
  obtain ⟨R,sub,lower,_,safe⟩ := prune_forbidden_differences Q D qs
  have upper := cap R sub safe
  exact ⟨Q,qs,size,cap,R,sub,safe,by omega⟩

end DenseSidon.Blocks

#print axioms DenseSidon.Blocks.sharp_forbidden_difference_matching
