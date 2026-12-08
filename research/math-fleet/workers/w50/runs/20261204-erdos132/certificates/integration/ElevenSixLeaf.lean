import DiameterIndependentHalf

namespace Erdos132.ElevenSixMaximum
open Finset Erdos132.PlanarGram (Plane)
open Erdos132.FieldTables (avoids)
open Erdos132.DiameterIndependentHalf (nbr Upper)
open OMA.S_erdos_132 (pairMultiplicity)

theorem directed_count {A : Finset Plane} {d : ℝ} (pos : 0<d) :
    (∑ a∈A,(nbr A d a).card)/2 = pairMultiplicity A d := by
  classical
  let F := A.offDiag.filter (fun e => dist e.1 e.2=d)
  have row (a : Plane) (aA : a∈A) :
      (F.filter (fun e => e.1=a)).card=(nbr A d a).card := by
    apply Finset.card_bij' (fun e _ => e.2) (fun b _ => (a,b))
    · intro e he
      obtain ⟨inside,eq⟩ := Finset.mem_filter.mp he
      obtain ⟨off,h⟩ := Finset.mem_filter.mp inside
      exact Finset.mem_filter.mpr ⟨(Finset.mem_offDiag.mp off).2.1,eq ▸ h⟩
    · intro b hb
      obtain ⟨bA,h⟩ := Finset.mem_filter.mp hb
      have ab : a≠b := by rintro rfl; exact pos.ne (by simpa using h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_offDiag.mpr ⟨aA,bA,ab⟩,h⟩,rfl⟩
    · intro e he
      apply Prod.ext
      · exact (Finset.mem_filter.mp he).2.symm
      · rfl
    · intro b hb
      rfl
  have all : F.filter (fun e => e.1∈A)=F := by
    apply Finset.filter_eq_self.mpr
    intro e he
    exact (Finset.mem_offDiag.mp (Finset.mem_filter.mp he).1).1
  have sum := Finset.sum_card_fiberwise_eq_card_filter F A Prod.fst
  rw [all] at sum
  have total : (∑ a∈A,(nbr A d a).card)=F.card := by
    rw [←sum]
    exact Finset.sum_congr rfl (fun a ha => (row a ha).symm)
  exact congrArg (fun t : ℕ => t/2) total

/-- If a maximum independent core has six sites, the graph on eleven sites
has a degree-one vertex whenever its diameter has multiplicity at most seven. -/
theorem exists_leaf (A : Finset Plane) (d : ℝ) (pos : 0<d) (upper : Upper A d)
    (size : A.card=11) (small : pairMultiplicity A d≤7)
    (cap : ∀ T⊆A, avoids T d → T.card≤6) : ∃ a∈A,(nbr A d a).card=1 := by
  classical
  let I := A.filter (fun p => (nbr A d p).card=0)
  let P := A.filter (fun p => ¬(nbr A d p).card=0)
  have partition : I.card+P.card=A.card :=
    Finset.card_filter_add_card_filter_not (s:=A) (fun p => (nbr A d p).card=0)
  have isolated (u : Plane) (hu : u∈I) (v : Plane) (hv : v∈A) : dist u v≠d := by
    intro eq
    have member : v∈nbr A d u := Finset.mem_filter.mpr ⟨hv,eq⟩
    have positive := Finset.card_pos.mpr ⟨v,member⟩
    have zero := (Finset.mem_filter.mp hu).2
    omega
  have ip : I.card≤3 := by
    by_contra! h
    obtain ⟨J,hJI,hJ⟩ := Finset.exists_subset_card_eq (show 4≤I.card by omega)
    have jA : J⊆A := fun _ hj => (Finset.mem_filter.mp (hJI hj)).1
    have sub : 6≤(A\J).card := by rw [Finset.card_sdiff_of_subset jA,hJ,size]; decide
    obtain ⟨T,hT,ts⟩ := Finset.exists_subset_card_eq sub
    have tA : T⊆A := fun _ ht => (Finset.mem_sdiff.mp (hT ht)).1
    obtain ⟨Q,hQ,qSize,qFree⟩ := Erdos132.DiameterIndependentHalf.even_half
      (m:=3) pos (fun u hu v hv => upper u (tA hu) v (tA hv)) ts
    have qA : Q⊆A := hQ.trans tA
    have dis : Disjoint J Q := Finset.disjoint_left.mpr fun _ hj hq =>
      (Finset.mem_sdiff.mp (hT (hQ hq))).2 hj
    have safe : avoids (J∪Q) d := by
      intro u hu v hv ne
      rcases Finset.mem_union.mp hu with hj|hq
      · exact isolated u (hJI hj) v ((Finset.union_subset jA qA) hv)
      rcases Finset.mem_union.mp hv with hj|hq'
      · simpa only [dist_comm u v] using isolated v (hJI hj) u (qA hq)
      · exact qFree u hq v hq' ne
    have lim := cap _ (Finset.union_subset jA qA) safe
    rw [Finset.card_union_of_disjoint dis,hJ] at lim
    omega
  by_contra! missing
  have lower : (∑ _∈P,2)≤∑ u∈P,(nbr A d u).card := by
    apply Finset.sum_le_sum
    intro u hu
    obtain ⟨hA,nonzero⟩ := Finset.mem_filter.mp hu
    have := missing u hA
    omega
  have ps : P⊆A := Finset.filter_subset _ _
  have total := Finset.sum_le_sum_of_subset_of_nonneg ps
    (f:=fun u => (nbr A d u).card) (fun _ _ _ => Nat.zero_le _)
  have exactCount := directed_count (A:=A) pos
  simp only [Finset.sum_const,nsmul_eq_mul] at lower
  omega

end Erdos132.ElevenSixMaximum
#print axioms Erdos132.ElevenSixMaximum.directed_count
#print axioms Erdos132.ElevenSixMaximum.exists_leaf
