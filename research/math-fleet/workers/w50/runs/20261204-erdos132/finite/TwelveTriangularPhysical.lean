import TwelveTriangularCount

namespace Erdos132.TwelveTriangular
open Finset
open Erdos132.PlanarGram (Plane sqDist)
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
noncomputable section

private theorem palette_possible (i : Code) : possible (3*palette i) := by
  exact (by decide +kernel : ∀ k : Code,possible (3*palette k)) i

private theorem level_of_square {L : ℝ} (pos : 0<L) {p r : Plane} {i j : Site} {d : ℤ}
    (hm : 3*sqDist p r=L*(level i j : ℝ)) (sq : sqDist p r=L*(d : ℝ)) :
    level i j=3*d := by
  rw [sq] at hm
  have e : L*(level i j : ℝ)=L*(3*(d : ℝ)) := by rw [←hm]; ring
  have e' := mul_left_cancel₀ pos.ne' e
  exact_mod_cast e'

/-- The original multiplicities on an arbitrary twelve-site set with the
scaled five-distance palette, an equilateral short triangle and a long pair. -/
theorem unordered_histogram (A : Finset Plane) (size : A.card=12)
    {o b c : Plane} (ho : o∈A) (hb : b∈A) (hc : c∈A) {L : ℝ} (pos : 0<L)
    (ob : sqDist o b=L) (oc : sqDist o c=L) (bc : sqDist b c=L)
    (pal : HasPalette A L) (long : ∃ p∈A,∃ r∈A,sqDist p r=L*9) :
    ([3,9,12,21,27] : List ℤ).map (fun d => pairMultiplicity A (radius L d))=expected := by
  classical
  obtain ⟨f,f0,f1,f2,measured⟩ := encoding A ho hb hc pos ob oc bc pal
  let S := univ.map f
  have mem (p : ↥A) : f p∈S := mem_map.mpr ⟨p,mem_univ _,rfl⟩
  have sizeS : S.card=12 := by simp [S,size]
  have fitS : fits S := by
    intro i hi j hj
    obtain ⟨p,_,rfl⟩ := mem_map.mp hi
    obtain ⟨r,_,rfl⟩ := mem_map.mp hj
    obtain ⟨k,hk⟩ := pal p.val p.property r.val r.property
    rw [level_of_square pos (measured p r) hk]
    exact palette_possible k
  obtain ⟨p,hp,r,hr,largest⟩ := long
  let i := f ⟨p,hp⟩
  let j := f ⟨r,hr⟩
  have d : level i j=27 := by
    exact level_of_square (d:=(9:ℤ)) pos (measured ⟨p,hp⟩ ⟨r,hr⟩) (by simpa using largest)
  have ne : i≠j := by
    intro equal
    rw [equal] at d
    norm_num [level,q] at d
  have anchor0 : (0 : Site)∈S := f0 ▸ mem ⟨o,ho⟩
  have anchor1 : (1 : Site)∈S := f1 ▸ mem ⟨b,hb⟩
  have anchor2 : (2 : Site)∈S := f2 ▸ mem ⟨c,hc⟩
  have usePair (a b : Site) (ha : a∈S) (hb : b∈S) (lt : a<b) (distance : level a b=27) :
      histogram S=expected := by
    apply profile_of_diameter sizeS fitS a b lt distance
    simpa only [required,insert_subset_iff,singleton_subset_iff] using
      And.intro anchor0 ⟨anchor1,anchor2,ha,hb⟩
  have profile : histogram S=expected := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact usePair i j (mem _) (mem _) lt d
    · exact usePair j i (mem _) (mem _) gt ((level_comm j i).trans d)
  have transfer (d : ℤ) (hd : 0≤d) := original_multiplicity f pos measured d hd
  simpa only [histogram,List.map_cons,List.map_nil,
    transfer 3 (by decide),transfer 9 (by decide),transfer 12 (by decide),
    transfer 21 (by decide),transfer 27 (by decide)] using profile

private theorem realised_rare {A : Finset Plane} {t : ℝ}
    (positive : 1≤pairMultiplicity A t) (bounded : pairMultiplicity A t≤A.card) : t∈rareDistances A := by
  classical
  let E := A.offDiag.filter (fun e => dist e.1 e.2=t)
  have count : 1≤E.card/2 := positive
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0<E.card by omega)
  exact mem_filter.mpr ⟨mem_image.mpr ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2⟩,positive,bounded⟩

private theorem distinct_radii {L : ℝ} (pos : 0<L) {d e : ℤ} (hd : 0≤d) (he : 0≤e) (different : d≠e) :
    radius L d≠radius L e := by
  intro equal
  have hd' : (0 : ℝ)≤(d : ℝ) := by exact_mod_cast hd
  have he' : (0 : ℝ)≤(e : ℝ) := by exact_mod_cast he
  have h := congrArg (fun x : ℝ => x^2) equal
  change (Real.sqrt (L*(d : ℝ)/3))^2=(Real.sqrt (L*(e : ℝ)/3))^2 at h
  rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)] at h
  have scaled : L*(d : ℝ)=L*(e : ℝ) := by linarith
  have units := mul_left_cancel₀ pos.ne' scaled
  exact different (by exact_mod_cast units)

theorem three_rare (A : Finset Plane) (size : A.card=12)
    {o b c : Plane} (ho : o∈A) (hb : b∈A) (hc : c∈A) {L : ℝ} (pos : 0<L)
    (ob : sqDist o b=L) (oc : sqDist o c=L) (bc : sqDist b c=L)
    (pal : HasPalette A L) (long : ∃ p∈A,∃ r∈A,sqDist p r=L*9) :
    3≤(rareDistances A).card := by
  classical
  have profile := unordered_histogram A size ho hb hc pos ob oc bc pal long
  have h12 : pairMultiplicity A (radius L 12)=12 :=
    congrArg (fun row : List ℕ => row.getD 2 0) profile
  have h21 : pairMultiplicity A (radius L 21)=12 :=
    congrArg (fun row : List ℕ => row.getD 3 0) profile
  have h27 : pairMultiplicity A (radius L 27)=3 :=
    congrArg (fun row : List ℕ => row.getD 4 0) profile
  have a : radius L 12∈rareDistances A := realised_rare (by omega) (by omega)
  have b' : radius L 21∈rareDistances A := realised_rare (by omega) (by omega)
  have c' : radius L 27∈rareDistances A := realised_rare (by omega) (by omega)
  have sub : ({radius L 12,radius L 21,radius L 27} : Finset ℝ)⊆rareDistances A := by
    simpa only [insert_subset_iff,singleton_subset_iff] using And.intro a ⟨b',c'⟩
  have bound := card_le_card sub
  have ab := distinct_radii pos (d:=12) (e:=21) (by decide) (by decide) (by decide)
  have ac := distinct_radii pos (d:=12) (e:=27) (by decide) (by decide) (by decide)
  have bc' := distinct_radii pos (d:=21) (e:=27) (by decide) (by decide) (by decide)
  simpa [ab,ac,bc'] using bound

end
end Erdos132.TwelveTriangular
#print axioms Erdos132.TwelveTriangular.unordered_histogram
#print axioms Erdos132.TwelveTriangular.three_rare
