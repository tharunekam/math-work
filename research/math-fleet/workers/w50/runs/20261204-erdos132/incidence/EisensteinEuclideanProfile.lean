import EisensteinFrequencyProfile
import EisensteinPlanarSites

namespace Erdos132.EisensteinEuclideanProfile

open Finset Erdos132.PlanarGram Erdos132.EisensteinTernary Erdos132.EisensteinTriangleFamily
open Erdos132.EisensteinPlanarFamily Erdos132.EisensteinCrossCounts Erdos132.EisensteinSparseCounts
open Erdos132.EisensteinSparseWinners Erdos132.EisensteinFamilyProfile
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open scoped Classical

/-- All ordered Euclidean pairs represented by the complete norm-counting list. -/
private noncomputable def edges (m : ℕ) (L : ℤ) : List (Plane × Plane) :=
  (words m).flatMap (fun w => (words m).flatMap (fun v =>
    ((tipPairs.filter (fun p => decide (normSq (encode w p.1) (encode v p.2)=L))).map
      (fun p => (embed (encode w p.1),embed (encode v p.2))))))

private theorem edges_length (m : ℕ) (L : ℤ) : (edges m L).length=orientedCount m L := by
  simp only [edges,orientedCount,rowCount,blockCount,List.length_flatMap,List.length_map]

/-- Physical coincidences cannot increase multiplicity beyond the complete enumeration. -/
theorem multiplicity_le_count (m : ℕ) (d : ℝ) (L : ℤ) (sq : d^2=(L : ℝ)) :
    pairMultiplicity (sites m) d ≤ orientedCount m L/2 := by
  classical
  let E := (sites m).offDiag.filter (fun e => dist e.1 e.2=d)
  have present (i : Index m) : List.ofFn i.1 ∈ words m := by
    simpa using words_complete (List.ofFn i.1)
  have cover : E ⊆ (edges m L).toFinset := by
    intro e he
    obtain ⟨x,y⟩ := e
    obtain ⟨off,hd⟩ := mem_filter.mp he
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp off
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    have val : (normSq (code m i) (code m j) : ℝ)=(L : ℝ) :=
      (embed_norm _ _).trans (by rw [hd,sq])
    have eq : normSq (code m i) (code m j)=L := by exact_mod_cast val
    have tips : (tipOfFin i.2,tipOfFin j.2)∈tipPairs := by
      generalize tipOfFin i.2=it
      generalize tipOfFin j.2=jt
      cases it <;> cases jt <;> decide
    apply List.mem_toFinset.mpr
    apply List.mem_flatMap.mpr
    refine ⟨List.ofFn i.1,present i,List.mem_flatMap.mpr ⟨List.ofFn j.1,present j,?_⟩⟩
    apply List.mem_map.mpr
    exact ⟨(tipOfFin i.2,tipOfFin j.2),List.mem_filter.mpr ⟨tips,decide_eq_true eq⟩,rfl⟩
  have card := (card_le_card cover).trans (edges m L).toFinset_card_le
  rw [edges_length] at card
  change E.card/2 ≤ _
  omega

private theorem occurs {A : Finset Plane} {d : ℝ} (h : d∈A.offDiag.image (fun p => dist p.1 p.2)) :
    1 ≤ pairMultiplicity A d := by
  classical
  obtain ⟨⟨a,b⟩,hab,hd⟩ := mem_image.mp h
  obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hab
  let F := A.offDiag.filter (fun p => dist p.1 p.2=d)
  have ht : 1 < F.card := one_lt_card.mpr ⟨(a,b),mem_filter.mpr ⟨hab,hd⟩,
    (b,a),mem_filter.mpr ⟨mem_offDiag.mpr ⟨hb,ha,hne.symm⟩,(dist_comm b a).trans hd⟩,
    fun he => hne (congrArg Prod.fst he)⟩
  change 1 ≤ F.card/2
  omega

theorem physical_profile (m k : ℕ) (valid : k ≤ m) :
    ∃ d∈rareDistances (sites m), grade ⌊d^2⌋=k ∧
      (k < m → pairMultiplicity (sites m) d≤2^m) := by
  classical
  obtain ⟨L,nz,occ,g,bound⟩ := frequency_profile m k valid
  obtain ⟨w,v,s,t,hw,hv,eq⟩ := norm_witness m L occ
  let x := embed (encode w s)
  let y := embed (encode v t)
  let d := dist x y
  have sq : d^2=(L : ℝ) := (embed_norm _ _).symm.trans (by exact_mod_cast eq)
  have ne : x≠y := by
    intro xy
    have zero : d=0 := dist_eq_zero.mpr xy
    rw [zero,zero_pow (by decide : 2≠0)] at sq
    exact nz (by exact_mod_cast sq.symm)
  have site_mem (u : List Bool) (hu : u.length=m) (a : Tip) : embed (encode u a)∈sites m := by
    obtain ⟨i,hi⟩ := word_model u hu a
    exact mem_image.mpr ⟨i,mem_univ _,congrArg embed hi⟩
  have edge : d∈(sites m).offDiag.image (fun p => dist p.1 p.2) :=
    mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨site_mem w hw s,site_mem v hv t,ne⟩,rfl⟩
  have mp := multiplicity_le_count m d L sq
  have external (h : k < m) : pairMultiplicity (sites m) d≤2^m := by
    have hk : k≠m := by omega
    have b : orientedCount m L/2≤2^m := by simpa [hk] using bound
    exact mp.trans b
  have upper : pairMultiplicity (sites m) d≤(sites m).card := by
    rw [sites_card]
    by_cases e : k=m
    · have b : orientedCount m L/2=3*2^m := by simpa [e] using bound
      omega
    · have h := external (by omega)
      omega
  exact ⟨d,mem_filter.mpr ⟨edge,occurs edge,upper⟩,by rwa [sq,Int.floor_intCast],external⟩

/-- At least m real distances occur in at most one third as many unordered
pairs as there are sites. -/
theorem many_sparse (m : ℕ) :
    m≤((rareDistances (sites m)).filter (fun d => pairMultiplicity (sites m) d≤2^m)).card := by
  classical
  let S := (rareDistances (sites m)).filter (fun d => pairMultiplicity (sites m) d≤2^m)
  have sub : range m⊆S.image (fun d => grade ⌊d^2⌋) := by
    intro k hk
    have h : k < m := mem_range.mp hk
    obtain ⟨d,hd,g,mul⟩ := physical_profile m k (by omega)
    exact mem_image.mpr ⟨d,mem_filter.mpr ⟨hd,mul h⟩,g⟩
  simpa [S] using (card_le_card sub).trans card_image_le

theorem many_rare (m : ℕ) : m+1≤(rareDistances (sites m)).card := by
  classical
  have sub : range (m+1)⊆(rareDistances (sites m)).image (fun d => grade ⌊d^2⌋) := by
    intro k hk
    have h := mem_range.mp hk
    obtain ⟨d,hd,g,_⟩ := physical_profile m k (by omega)
    exact mem_image.mpr ⟨d,hd,g⟩
  simpa using (card_le_card sub).trans card_image_le

private def other (a : Fin 3) (b : Bool) : Fin 3 := a+(if b then 1 else 2)

private theorem other_ne (a : Fin 3) (b : Bool) : a≠other a b := by
  fin_cases a <;> cases b <;> decide

private theorem other_injective (a : Fin 3) : Function.Injective (other a) := by
  intro b c
  fin_cases a <;> cases b <;> cases c <;> decide

/-- The terminal Euclidean side length occurs in exactly three times the
number of binary words, hence exactly once per site on average. -/
theorem terminal_exact (m : ℕ) :
    pairMultiplicity (sites m) (Real.sqrt ((3 : ℝ)^m))=3*2^m := by
  classical
  let d := Real.sqrt ((3 : ℝ)^m)
  let E := (sites m).offDiag.filter (fun e => dist e.1 e.2=d)
  let pointAt := fun i : Index m => embed (code m i)
  let second : Index m × Bool → Index m := fun p => (p.1.1,other p.1.2 p.2)
  let f := fun p : Index m × Bool => (pointAt p.1,pointAt (second p))
  have pointInj : Function.Injective pointAt := embed_injective.comp (code_injective m)
  have includeSite (i : Index m) : pointAt i∈sites m := mem_image_of_mem _ (mem_univ i)
  have finj : Function.Injective f := by
    intro p q eq
    obtain ⟨i,b⟩ := p
    obtain ⟨j,c⟩ := q
    have ij : i=j := pointInj (congrArg Prod.fst eq)
    subst j
    have tgt := pointInj (congrArg Prod.snd eq)
    have same : other i.2 b=other i.2 c := congrArg Prod.snd tgt
    exact Prod.ext rfl (other_injective i.2 same)
  have image_mem (p : Index m × Bool) : f p∈E := by
    have diff : pointAt p.1≠pointAt (second p) := by
      intro eq
      exact other_ne p.1.2 p.2 (congrArg Prod.snd (pointInj eq))
    apply mem_filter.mpr
    refine ⟨mem_offDiag.mpr ⟨includeSite _,includeSite _,diff⟩,?_⟩
    exact terminal_distance p.1.1 p.1.2 (other p.1.2 p.2) (other_ne p.1.2 p.2)
  have hsize : 2*(3*2^m)≤E.card := by
    have inj := card_le_card_of_injOn (s:=(univ : Finset (Index m × Bool))) (t:=E) f
      (fun p _ => image_mem p) finj.injOn
    simpa [Index,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using inj
  have sq : d^2=(((3:ℤ)^m : ℤ) : ℝ) := by
    dsimp [d]
    rw [Real.sq_sqrt (by positivity)]
    norm_cast
  have up := multiplicity_le_count m d ((3:ℤ)^m) sq
  rw [Erdos132.EisensteinTerminalCount.terminal_count] at up
  change E.card/2=3*2^m
  change E.card/2≤3*2^m at up
  omega

end Erdos132.EisensteinEuclideanProfile

#print axioms Erdos132.EisensteinEuclideanProfile.multiplicity_le_count
#print axioms Erdos132.EisensteinEuclideanProfile.many_sparse
#print axioms Erdos132.EisensteinEuclideanProfile.many_rare
#print axioms Erdos132.EisensteinEuclideanProfile.terminal_exact
