import SaturatedEven

namespace Erdos132.MarkedCoreTransfer

open Finset
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open scoped Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)
noncomputable def spectrum (A : Finset Plane) : Finset ℝ := A.offDiag.image (fun e => dist e.1 e.2)
noncomputable def arcs (A : Finset Plane) (d : ℝ) : Finset (Plane × Plane) :=
  A.offDiag.filter (fun e => dist e.1 e.2=d)

theorem arcs_mono {A B : Finset Plane} (sub : A⊆B) (d : ℝ) : arcs A d⊆arcs B d := by
  intro e he
  obtain ⟨off,label⟩ := mem_filter.mp he
  obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp off
  exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨sub ha,sub hb,ne⟩,label⟩

theorem spectrum_mono {A B : Finset Plane} (sub : A⊆B) : spectrum A⊆spectrum B := by
  intro d hd
  obtain ⟨⟨x,y⟩,off,rfl⟩ := mem_image.mp hd
  obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp off
  exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨sub hx,sub hy,ne⟩,rfl⟩

theorem multiplicity_mono {A B : Finset Plane} (sub : A⊆B) (d : ℝ) :
    pairMultiplicity A d≤pairMultiplicity B d := by
  have bound := card_le_card (arcs_mono sub d)
  change (arcs A d).card/2≤(arcs B d).card/2
  omega

/-- Deleting one endpoint of a genuinely singleton distance removes its label.
The contrary would give four distinct ordered presentations of that distance. -/
theorem erase_singleton {A : Finset Plane} {v w : Plane} {d : ℝ}
    (hv : v∈A) (hw : w∈A) (ne : v≠w) (edge : dist v w=d)
    (single : pairMultiplicity A d=1) : d∉spectrum (A.erase v) := by
  classical
  intro still
  let O := arcs (A.erase v) d
  let E : Finset (Plane×Plane) := {(v,w),(w,v)}
  have apart : (v,w)≠(w,v) := fun eq => ne (congrArg Prod.fst eq)
  have two : E.card=2 := by simp [E,apart]
  have present : 0<pairMultiplicity (A.erase v) d := CollinearRare.realized_pos still
  change 0<O.card/2 at present
  have each : E⊆arcs A d := by
    intro e he
    simp only [E,mem_insert,mem_singleton] at he
    rcases he with rfl | rfl
    · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hv,hw,ne⟩,edge⟩
    · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hw,hv,ne.symm⟩,(dist_comm _ _).trans edge⟩
  have dis : Disjoint O E := by
    apply disjoint_left.mpr
    intro e he second
    obtain ⟨h1,h2,_⟩ := mem_offDiag.mp (mem_filter.mp he).1
    have first := (mem_erase.mp h1).1
    have last := (mem_erase.mp h2).1
    simp only [E,mem_insert,mem_singleton] at second
    rcases second with rfl|rfl
    · exact first rfl
    · exact last rfl
  have sub : O∪E⊆arcs A d := by
    intro e he
    rcases mem_union.mp he with old | pairmem
    · exact arcs_mono (erase_subset v A) d old
    · exact each pairmem
  have bound := card_le_card sub
  rw [card_union_of_disjoint dis,two] at bound
  change (arcs A d).card/2=1 at single
  omega

/-- Under failure at the even palette boundary one may keep every marked
point of B, provided each of B's labels has two witnesses within B. -/
theorem protected_deletion {A B : Finset Plane} {m : ℕ} (hm : 1 ≤ m)
    (size : A.card=2*m) (maximal : (spectrum A).card=m) (few : (rareDistances A).card≤1)
    (sub : B⊆A) (repeated : ∀d∈spectrum B,2≤pairMultiplicity B d) :
    ∃v∈A, B⊆A.erase v ∧ (spectrum (A.erase v)).card≤ m-1 := by
  classical
  have two : 2≤A.card := by omega
  have budget := FrequencyBudget.distinct_lt_rare_add_half A two
  change (spectrum A).card<(rareDistances A).card+A.card/2 at budget
  have pos : 0<(rareDistances A).card := by omega
  obtain ⟨d,hd⟩ := card_pos.mp pos
  have single := (FrequencyBudget.even_saturated_counts A m hm size maximal d hd few).1
  have hdA : d∈spectrum A := (mem_filter.mp hd).1
  have noB : d∉spectrum B := by
    intro old
    have enough := repeated d old
    have le := multiplicity_mono sub d
    omega
  obtain ⟨⟨p,q⟩,off,edge⟩ := mem_image.mp hdA
  obtain ⟨hp,hq,ne⟩ := mem_offDiag.mp off
  have choose {v w : Plane} (vA : v∈A) (wA : w∈A) (diff : v≠w)
      (vw : dist v w=d) (outside : v∉B) :
      ∃v∈A,B⊆A.erase v ∧ (spectrum (A.erase v)).card≤ m-1 := by
    have miss := erase_singleton vA wA diff vw single
    have keep : B⊆A.erase v := by
      intro z hz
      exact mem_erase.mpr ⟨fun eq => outside (eq ▸ hz),sub hz⟩
    have small : spectrum (A.erase v)⊆(spectrum A).erase d := by
      intro t ht
      exact mem_erase.mpr ⟨fun eq => miss (eq ▸ ht),spectrum_mono (erase_subset v A) ht⟩
    have cap := card_le_card small
    rw [card_erase_of_mem hdA,maximal] at cap
    exact ⟨v,vA,keep,cap⟩
  by_cases pB : p∈B
  · have qB : q∉B := fun hit => noB (mem_image.mpr ⟨(p,q),mem_offDiag.mpr ⟨pB,hit,ne⟩,edge⟩)
    exact choose hq hp ne.symm ((dist_comm _ _).trans edge) qB
  · exact choose hp hq ne edge pB

/-- A spectrum-limited theorem for marked extensions lifts through the next
saturated even population for the actual canonical Euclidean rare distances. -/
theorem interval {A B : Finset Plane} {q : ℕ} (sub : B⊆A) (two : 2≤A.card)
    (upper : A.card≤2*q+4) (repeated : ∀d∈spectrum B,2≤pairMultiplicity B d)
    (rare_small : (spectrum A).card≤q+1 → 2≤(rareDistances A).card)
    (capacity : ∀T : Finset Plane,B⊆T → (spectrum T).card≤q+1 → T.card≤2*q+1) :
    2≤(rareDistances A).card := by
  by_contra! few
  have budget := FrequencyBudget.distinct_lt_rare_add_half A two
  change (spectrum A).card<(rareDistances A).card+A.card/2 at budget
  by_cases small : (spectrum A).card≤q+1
  · have already := rare_small small
    omega
  have size : A.card=2*(q+2) := by omega
  have maximal : (spectrum A).card=q+2 := by omega
  obtain ⟨v,hv,keep,cap⟩ := protected_deletion (m:=q+2) (by omega) size maximal (by omega) sub repeated
  have bound := capacity (A.erase v) keep (by omega)
  rw [card_erase_of_mem hv] at bound
  omega

#print axioms erase_singleton
#print axioms protected_deletion
#print axioms interval

end Erdos132.MarkedCoreTransfer
