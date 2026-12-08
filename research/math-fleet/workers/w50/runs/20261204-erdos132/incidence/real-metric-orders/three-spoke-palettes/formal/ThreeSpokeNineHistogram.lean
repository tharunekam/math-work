import ThreeSpokeNineGeometry

namespace Erdos132.ThreeSpokeSixSlots
open Finset Erdos132.PlanarGram Erdos132.QuadraticPalette Erdos132.ThreeSpokeProfiles
open OMA.S_erdos_132 (pairMultiplicity)

theorem five_nonnegative (q : Bool) (d : K) (mem : d∈five q) : 0≤ev d := by
  have gr := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have root := Real.sqrt_nonneg (3:ℝ)
  have nonneg (k : Fin 3) : 0≤ev (colour q k) := by
    cases q <;> fin_cases k <;> norm_num [colour,ev_low,ev_high] <;>
      nlinarith [sq_nonneg (Real.sqrt 3-2)]
  simp only [five,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  exacts [nonneg 0,nonneg 1,nonneg 2,by simp,by simp]

/-- These are the five canonical unordered multiplicities of the actual
nine-point set, in increasing cross-level order followed by the two
internal levels. Different choices of pins may describe the same set. -/
theorem canonical_nine_histogram (T : Finset Code) (sz : T.card=6)
    {s : ℝ} (pos : 0<s) {h : Shape} {q : Bool}
    (loc : Node→Plane) (inj : Set.InjOn loc ↑(nodes T))
    (F : Pins s h q (loc (.inl 0)) (loc (.inl 1)) (loc (.inl 2)))
    (S : ∀p∈T,Spoke s q (loc (.inl 0)) (loc (.inl 1)) (loc (.inl 2)) (loc (.inr p)) p)
    (pair : ∀p∈T,∀z∈T,p≠z→∃d∈five q,lengthSq s (loc (.inr p)) (loc (.inr z))=ev d) :
    (five q).map (fun d=>pairMultiplicity ((nodes T).image loc) (Real.sqrt (ev d/s))) ∈
      publishedRows q := by
  have allowed (p : Code) (hp : p∈T) := Spoke.valid F (S p hp)
  have inc : T⊆pool h q := fun p hp=>mem_filter.mpr ⟨mem_univ _,allowed p hp⟩
  have compat (p : Code) (hp : p∈T) (z : Code) (hz : z∈T) (ne : p≠z) :
      adjacent h q p z=true := by
    obtain ⟨d,mem,sq⟩ := pair p hp z hz ne
    exact Spoke.compatible F (S p hp) (S z hz) mem sq
  have cl : complete h q T=true := by
    apply decide_eq_true
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨off,bad⟩ := mem_filter.mp he
    obtain ⟨p,z,ne⟩ := mem_offDiag.mp off
    have good := compat _ p _ z ne
    rw [good] at bad
    contradiction
  have val : (five q).map (fun d=>pairMultiplicity ((nodes T).image loc)
      (Real.sqrt (ev d/s)))=rawHistogram h q T := by
    apply List.map_congr_left
    intro d hd
    exact multiplicity_eq T pos loc inj F S d (five_nonnegative q d hd)
  rw [val,raw_score h q T sz inc cl]
  exact exact_profile h q T sz allowed compat

#print axioms five_nonnegative
#print axioms canonical_nine_histogram
end Erdos132.ThreeSpokeSixSlots
