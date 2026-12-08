import NonagonCubicSound
import NonagonGramPage00
import NonagonGramPage01
import NonagonGramPage02
import NonagonGramPage03
import NonagonGramPage04
import NonagonGramPage05
import NonagonGramPage06
import NonagonGramPage07
import NonagonGramPage08
import NonagonGramPage09
import NonagonGramPage10
import NonagonGramPage11
import NonagonGramPage12
import NonagonGramPage13
import NonagonGramPage14
import NonagonGramPage15
import NonagonGramPage16
import NonagonGramPage17
import NonagonGramPage18
import NonagonGramPage19
import NonagonGramPage20
import NonagonGramPage21
import NonagonGramPage22
import NonagonGramPage23
import NonagonGramPage24
import NonagonGramPage25
import NonagonGramPage26
import NonagonGramPage27
import NonagonGramPage28
import NonagonGramPage29
import NonagonGramPage30
import NonagonGramPage31
import NonagonGramPage32
import NonagonGramPage33
import NonagonGramPage34
import NonagonGramPage35
import NonagonGramPage36
import NonagonGramPage37
import NonagonGramPage38
import NonagonGramPage39
import NonagonOrbitPage00
import NonagonOrbitPage01
import NonagonOrbitPage02
import NonagonOrbitPage03
import NonagonOrbitPage04
import NonagonOrbitPage05
import NonagonOrbitPage06
import NonagonOrbitPage07
import NonagonOrbitPage08
import NonagonOrbitPage09
import NonagonOrbitPage10
import NonagonOrbitPage11
import NonagonOrbitPage12
import NonagonOrbitPage13
import NonagonOrbitPage14
import NonagonOrbitPage15
import NonagonOrbitPage16
import NonagonOrbitPage17
import NonagonOrbitPage18
import NonagonOrbitPage19
import NonagonOrbitPage20
import NonagonOrbitPage21
import NonagonOrbitPage22
import NonagonOrbitPage23
import NonagonOrbitPage24
import NonagonOrbitPage25
import NonagonOrbitPage26
import NonagonOrbitPage27
import NonagonOrbitPage28
import NonagonOrbitPage29
import NonagonOrbitPage30
import NonagonOrbitPage31
import NonagonOrbitPage32
import NonagonOrbitPage33
import NonagonOrbitPage34
import NonagonOrbitPage35
import NonagonOrbitPage36
import NonagonOrbitPage37
import NonagonOrbitPage38
import NonagonOrbitPage39
import NonagonOrbitPage40
import NonagonOrbitPage41
import NonagonOrbitPage42
import NonagonOrbitPage43
import NonagonOrbitPage44
import NonagonOrbitPage45
import NonagonOrbitPage46
import NonagonOrbitPage47
import NonagonOrbitPage48
import NonagonOrbitPage49
import NonagonOrbitPage50
import NonagonOrbitPage51
import NonagonOrbitPage52
import NonagonOrbitPage53
import NonagonOrbitPage54
import NonagonOrbitPage55
import NonagonOrbitPage56
import NonagonOrbitPage57
import NonagonOrbitPage58
import NonagonOrbitPage59
import NonagonOrbitPage60
import NonagonOrbitPage61
import NonagonOrbitPage62
import NonagonOrbitPage63

namespace Erdos132.NonagonGram
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private def bank := page00 ++ page01 ++ page02 ++ page03 ++ page04 ++ page05 ++ page06 ++ page07 ++ page08 ++ page09 ++ page10 ++ page11 ++ page12 ++ page13 ++ page14 ++ page15 ++ page16 ++ page17 ++ page18 ++ page19 ++ page20 ++ page21 ++ page22 ++ page23 ++ page24 ++ page25 ++ page26 ++ page27 ++ page28 ++ page29 ++ page30 ++ page31 ++ page32 ++ page33 ++ page34 ++ page35 ++ page36 ++ page37 ++ page38 ++ page39

private theorem bank_checked : bank.all accepted=true := by
  simp only [bank,List.all_append,checked00,checked01,checked02,checked03,checked04,checked05,checked06,checked07,checked08,checked09,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,checked23,checked24,checked25,checked26,checked27,checked28,checked29,checked30,checked31,checked32,checked33,checked34,checked35,checked36,checked37,checked38,checked39,Bool.and_self]

private theorem keys : bank.map Prod.fst=representatives.toList := by decide +kernel

private theorem table (b : Nat) (small : b<64) : ∃ a,blockCovered b a=true := by
  by_cases at00 : b=0
  · subst b; exact ⟨hints00,covered00⟩
  by_cases at01 : b=1
  · subst b; exact ⟨hints01,covered01⟩
  by_cases at02 : b=2
  · subst b; exact ⟨hints02,covered02⟩
  by_cases at03 : b=3
  · subst b; exact ⟨hints03,covered03⟩
  by_cases at04 : b=4
  · subst b; exact ⟨hints04,covered04⟩
  by_cases at05 : b=5
  · subst b; exact ⟨hints05,covered05⟩
  by_cases at06 : b=6
  · subst b; exact ⟨hints06,covered06⟩
  by_cases at07 : b=7
  · subst b; exact ⟨hints07,covered07⟩
  by_cases at08 : b=8
  · subst b; exact ⟨hints08,covered08⟩
  by_cases at09 : b=9
  · subst b; exact ⟨hints09,covered09⟩
  by_cases at10 : b=10
  · subst b; exact ⟨hints10,covered10⟩
  by_cases at11 : b=11
  · subst b; exact ⟨hints11,covered11⟩
  by_cases at12 : b=12
  · subst b; exact ⟨hints12,covered12⟩
  by_cases at13 : b=13
  · subst b; exact ⟨hints13,covered13⟩
  by_cases at14 : b=14
  · subst b; exact ⟨hints14,covered14⟩
  by_cases at15 : b=15
  · subst b; exact ⟨hints15,covered15⟩
  by_cases at16 : b=16
  · subst b; exact ⟨hints16,covered16⟩
  by_cases at17 : b=17
  · subst b; exact ⟨hints17,covered17⟩
  by_cases at18 : b=18
  · subst b; exact ⟨hints18,covered18⟩
  by_cases at19 : b=19
  · subst b; exact ⟨hints19,covered19⟩
  by_cases at20 : b=20
  · subst b; exact ⟨hints20,covered20⟩
  by_cases at21 : b=21
  · subst b; exact ⟨hints21,covered21⟩
  by_cases at22 : b=22
  · subst b; exact ⟨hints22,covered22⟩
  by_cases at23 : b=23
  · subst b; exact ⟨hints23,covered23⟩
  by_cases at24 : b=24
  · subst b; exact ⟨hints24,covered24⟩
  by_cases at25 : b=25
  · subst b; exact ⟨hints25,covered25⟩
  by_cases at26 : b=26
  · subst b; exact ⟨hints26,covered26⟩
  by_cases at27 : b=27
  · subst b; exact ⟨hints27,covered27⟩
  by_cases at28 : b=28
  · subst b; exact ⟨hints28,covered28⟩
  by_cases at29 : b=29
  · subst b; exact ⟨hints29,covered29⟩
  by_cases at30 : b=30
  · subst b; exact ⟨hints30,covered30⟩
  by_cases at31 : b=31
  · subst b; exact ⟨hints31,covered31⟩
  by_cases at32 : b=32
  · subst b; exact ⟨hints32,covered32⟩
  by_cases at33 : b=33
  · subst b; exact ⟨hints33,covered33⟩
  by_cases at34 : b=34
  · subst b; exact ⟨hints34,covered34⟩
  by_cases at35 : b=35
  · subst b; exact ⟨hints35,covered35⟩
  by_cases at36 : b=36
  · subst b; exact ⟨hints36,covered36⟩
  by_cases at37 : b=37
  · subst b; exact ⟨hints37,covered37⟩
  by_cases at38 : b=38
  · subst b; exact ⟨hints38,covered38⟩
  by_cases at39 : b=39
  · subst b; exact ⟨hints39,covered39⟩
  by_cases at40 : b=40
  · subst b; exact ⟨hints40,covered40⟩
  by_cases at41 : b=41
  · subst b; exact ⟨hints41,covered41⟩
  by_cases at42 : b=42
  · subst b; exact ⟨hints42,covered42⟩
  by_cases at43 : b=43
  · subst b; exact ⟨hints43,covered43⟩
  by_cases at44 : b=44
  · subst b; exact ⟨hints44,covered44⟩
  by_cases at45 : b=45
  · subst b; exact ⟨hints45,covered45⟩
  by_cases at46 : b=46
  · subst b; exact ⟨hints46,covered46⟩
  by_cases at47 : b=47
  · subst b; exact ⟨hints47,covered47⟩
  by_cases at48 : b=48
  · subst b; exact ⟨hints48,covered48⟩
  by_cases at49 : b=49
  · subst b; exact ⟨hints49,covered49⟩
  by_cases at50 : b=50
  · subst b; exact ⟨hints50,covered50⟩
  by_cases at51 : b=51
  · subst b; exact ⟨hints51,covered51⟩
  by_cases at52 : b=52
  · subst b; exact ⟨hints52,covered52⟩
  by_cases at53 : b=53
  · subst b; exact ⟨hints53,covered53⟩
  by_cases at54 : b=54
  · subst b; exact ⟨hints54,covered54⟩
  by_cases at55 : b=55
  · subst b; exact ⟨hints55,covered55⟩
  by_cases at56 : b=56
  · subst b; exact ⟨hints56,covered56⟩
  by_cases at57 : b=57
  · subst b; exact ⟨hints57,covered57⟩
  by_cases at58 : b=58
  · subst b; exact ⟨hints58,covered58⟩
  by_cases at59 : b=59
  · subst b; exact ⟨hints59,covered59⟩
  by_cases at60 : b=60
  · subst b; exact ⟨hints60,covered60⟩
  by_cases at61 : b=61
  · subst b; exact ⟨hints61,covered61⟩
  by_cases at62 : b=62
  · subst b; exact ⟨hints62,covered62⟩
  by_cases at63 : b=63
  · subst b; exact ⟨hints63,covered63⟩
  omega

theorem valid_archive {c : Nat} (bound : c<262144) (valid : admissible c=true) :
    ∃ h,validLink c h=true := by
  obtain ⟨a,checked⟩ := table (c/4096) (by omega)
  have k : c%4096 ∈ List.range 4096 := List.mem_range.mpr (by omega)
  have row := List.all_eq_true.mp checked (c%4096) k
  have recover : 4096*(c/4096)+c%4096=c := by omega
  have yes : validLink c ((a[c%4096]?).getD 0)=true := by
    simpa only [recover,valid,Bool.not_true,Bool.false_or] using row
  exact ⟨_,yes⟩

/-- Every ordered symmetric nonagon rank pattern using all five distances
and having strictly increasing forward and backward rows is impossible in
the Euclidean plane. -/
theorem all_codes {c : Nat} (bound : c<262144) (valid : admissible c=true)
    {x : Site → ℝ × ℝ} {g : Gap → ℝ} (positive : ∀ k,0<g k) : ¬Fits x g c := by
  intro fit
  obtain ⟨h,link⟩ := valid_archive bound valid
  have facts : (0<h ∧ archiveIndex h<representatives.size) ∧
      ∀ i j,level c i j=level (archiveCode h) (relabel (symmetry h) i) (relabel (symmetry h) j) := by
    simpa [validLink,List.all_eq_true] using link
  have idx := facts.1.2
  have archive : archiveCode h∈representatives.toList := by
    have same : archiveCode h=representatives[archiveIndex h]'idx := by simp [archiveCode,idx]
    rw [same]
    exact Array.mem_def.mp (Array.getElem_mem idx)
  rw [←keys] at archive
  obtain ⟨entry,inside,eq⟩ := List.mem_map.mp archive
  have passed := List.all_eq_true.mp bank_checked entry inside
  obtain ⟨r,terms⟩ := entry
  change r=archiveCode h at eq
  subst r
  apply rejected passed positive (x:=fun j => x (undo (symmetry h) j))
  intro i j
  rw [fit]
  have mapped := facts.2 (undo (symmetry h) i) (undo (symmetry h) j)
  rw [right_inverse,right_inverse] at mapped
  simp only [linearValue,distance,mapped]

end Erdos132.NonagonGram
#print axioms Erdos132.NonagonGram.valid_archive
#print axioms Erdos132.NonagonGram.all_codes
