import ObserverPaletteGeometry

namespace Erdos132.SingletonChordRemoval
open Finset CircleRootEnclosure ObserverPaletteGeometry
open CircleIncidence (Plane)
open TwoRingGeometry (spectrum)
open OMA.S_erdos_132 (pairMultiplicity)
open PinnedIncidences (edges)
open scoped Classical

/-- Removing either endpoint of a distance used by only one unordered
pair eliminates that distance from the entire ambient palette. -/
theorem lost {A : Finset Plane} {a b : Plane} {d : ℝ}
    (ha : a∈A) (hb : b∈A) (ne : a≠b) (eq : dist a b=d)
    (once : pairMultiplicity A d≤1) : d∉spectrum (A.erase a) := by
  classical
  have ab : (a,b)∈edges A d := mem_filter.mpr ⟨mem_offDiag.mpr ⟨ha,hb,ne⟩,eq⟩
  have ba : (b,a)∈edges A d := mem_filter.mpr ⟨mem_offDiag.mpr ⟨hb,ha,ne.symm⟩,(dist_comm b a).trans eq⟩
  intro h
  obtain ⟨⟨x,y⟩,off,xy⟩:=mem_image.mp h
  obtain ⟨hx,hy,apart⟩:=mem_offDiag.mp off
  obtain ⟨xa,inX⟩:=mem_erase.mp hx
  obtain ⟨ya,inY⟩:=mem_erase.mp hy
  have third : (x,y)∈edges A d := mem_filter.mpr ⟨mem_offDiag.mpr ⟨inX,inY,apart⟩,xy⟩
  have three : 2<(edges A d).card := two_lt_card_iff.mpr
    ⟨(a,b),(b,a),(x,y),ab,ba,third,(fun e=>ne (congrArg Prod.fst e)),
      (fun e=>xa (congrArg Prod.fst e).symm),(fun e=>ya (congrArg Prod.snd e).symm)⟩
  rw [PinnedIncidences.twice_multiplicity] at three
  omega

/-- A regular polygon that stays more than half full after one deletion
never realizes a singleton ambient label. Some endpoint of that label can
therefore be removed without touching any occupied polygon vertex. -/
theorem preserve {A C : Finset Plane} {o : Plane} {t : ℕ} (ht : 0<t) (u : ℂˣ)
    (sub : C⊆A) (cover : C⊆TwoPhaseCircle.grid t ht o u) (room : t+2<2*C.card)
    {d : ℝ} (used : d∈spectrum A) (once : pairMultiplicity A d≤1) :
    ∃a∈A, C⊆A.erase a ∧ (spectrum (A.erase a)).card+1≤(spectrum A).card := by
  classical
  obtain ⟨⟨a,b⟩,off,eq⟩:=mem_image.mp used
  obtain ⟨ha,hb,ne⟩:=mem_offDiag.mp off
  change dist a b=d at eq
  have vanish:=lost ha hb ne eq once
  have oldMiss : d∉spectrum C := by
    intro h
    have calcSize : C.card≤(C.erase a).card+1 := by
      by_cases mem : a∈C
      · rw [card_erase_of_mem mem];omega
      · rw [erase_eq_of_notMem mem];omega
    have cfull:=DenseRegularPolygon.spectrum_full ht o u.ne_zero C cover (by omega)
    have afull:=DenseRegularPolygon.spectrum_full ht o u.ne_zero (C.erase a)
      ((erase_subset _ _).trans cover) (by omega)
    have ds : d∈spectrum (C.erase a) := by rwa [afull,←cfull]
    exact vanish (spectrum_mono (show C.erase a⊆A.erase a by
      intro x hx
      exact mem_erase.mpr ⟨(mem_erase.mp hx).1,sub (mem_erase.mp hx).2⟩) ds)
  have choose : ∃v∈A, v∉C ∧ d∉spectrum (A.erase v) := by
    by_cases ac : a∈C
    · have bc : b∉C := fun inB=>oldMiss (mem_image.mpr ⟨(a,b),mem_offDiag.mpr ⟨ac,inB,ne⟩,eq⟩)
      exact ⟨b,hb,bc,lost hb ha ne.symm ((dist_comm b a).trans eq) once⟩
    · exact ⟨a,ha,ac,vanish⟩
  obtain ⟨v,hv,nc,missing⟩:=choose
  have subset : spectrum (A.erase v)⊆(spectrum A).erase d := by
    intro e he
    exact mem_erase.mpr ⟨fun ed=>missing (ed ▸ he),spectrum_mono (erase_subset _ _) he⟩
  have small:=card_le_card subset
  rw [card_erase_of_mem used] at small
  have pos:=card_pos.mpr ⟨d,used⟩
  refine ⟨v,hv,?_,by omega⟩
  intro x hx
  exact mem_erase.mpr ⟨(fun eq=>nc (eq ▸ hx)),sub hx⟩

end Erdos132.SingletonChordRemoval
#print axioms Erdos132.SingletonChordRemoval.lost
#print axioms Erdos132.SingletonChordRemoval.preserve
