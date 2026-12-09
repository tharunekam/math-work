import PuncturedTwelveOrbit
import SixColourWords

namespace Erdos132.PuncturedWord
open Erdos132.CircleChordProgressions renaming sq → chordNormSq, sq_pos → chordNormSq_pos
open Erdos132.PuncturedWalk (displacement twelve_punctured_orbit)

def actual : String := "001232451431032421545545343022544303213501410054112125035201230345"
def walk (i : Fin 12) : Fin 12 :=
  ([9,2,0,1,3,8,11,4,7,10,6,5] : List (Fin 12))[i.val]?.getD 0
def hue (a b : Fin 12) : Nat :=
  let i := min a.val b.val
  let j := max a.val b.val
  let index := i*(23-i)/2+j-i-1
  ((actual.toList[index]?).getD '0').toNat-'0'.toNat
private def lag (k : Nat) : Nat :=
  ([0,1,5,3,2,4,4,2,3,5,1] : List Nat)[k-1]?.getD 0

set_option maxRecDepth 100000 in
theorem same_catalogue_word :
    Erdos132.SixColourFacets.words12[12]?=some actual := by decide

set_option maxRecDepth 100000 in
theorem walk_injective : Function.Injective walk := by decide

set_option maxRecDepth 100000 in
theorem walk_covers : ∀ a : Fin 12, ∃ i : Fin 12, walk i=a := by decide

set_option maxRecDepth 100000 in
theorem lag_table : ∀ a b : Fin 12, a<b →
    hue (walk b) (walk a)=lag (b.val-a.val) := by decide

private def reduce (i : Nat) : Fin 12 := ⟨i%12,Nat.mod_lt _ (by decide)⟩
def point (site : Fin 12 → ℂ) (i : Nat) : ℂ := site (walk (reduce i))
private def step (site : Fin 12 → ℂ) (i : Nat) : ℂ := point site (i+1)-point site i

private theorem distinct {site : Fin 12 → ℂ} (hinj : Function.Injective site)
    {i j : Nat} (hi : i<12) (hj : j<12) (different : i≠j) :
    point site i ≠ point site j := by
  intro e
  have f := congrArg Fin.val (walk_injective (hinj e))
  exact different (by simpa only [reduce,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using f)

private theorem interval {site : Fin 12 → ℂ} (hinj : Function.Injective site)
    {value : Nat → ℝ} (observed : ∀ a b, a≠b → chordNormSq (site a-site b)=value (hue a b))
    {i k : Nat} (hk : 0<k) (bound : i+k≤11) :
    chordNormSq (point site (i+k)-point site i)=value (lag k) := by
  have hi : i<12 := by omega
  have hj : i+k<12 := by omega
  have hi' : (reduce i).val=i := Nat.mod_eq_of_lt hi
  have hj' : (reduce (i+k)).val=i+k := Nat.mod_eq_of_lt hj
  have ordered : reduce i < reduce (i+k) := by
    change (reduce i).val < (reduce (i+k)).val
    rw [hi',hj']
    omega
  have pts := distinct hinj hj hi (by omega)
  have different : walk (reduce (i+k))≠walk (reduce i) := by
    intro eq
    exact pts (congrArg site eq)
  have tags := lag_table (reduce i) (reduce (i+k)) ordered
  have gap : i+k-i=k := by omega
  rw [hi',hj',gap] at tags
  exact (observed _ _ different).trans (congrArg value tags)

private theorem partial (site : Fin 12 → ℂ) (i : Nat) :
    displacement (step site) i=point site i-point site 0 := by
  induction i with
  | zero => simp [displacement]
  | succ i ih => rw [displacement,ih,step]; ring

/-- Every injective realization of the specified twelve-site equality word
lies on a scaled, translated orbit of a nontrivial thirteenth root of unity.
The circular order is a relabeling, recorded explicitly in `walk`. -/
theorem from_word (site : Fin 12 → ℂ) (hinj : Function.Injective site) (value : Nat → ℝ)
    (observed : ∀ a b, a≠b → chordNormSq (site a-site b)=value (hue a b)) :
    ∃ W q : ℂ, W≠0 ∧ q^13=1 ∧ q≠1 ∧ ∀ i, i≤11 →
      point site i=point site 0+W*(q^i-1) := by
  have first (i : Nat) (hi : i≤10) : chordNormSq (step site i)=value (lag 1) :=
    interval hinj observed (by decide) (by omega)
  have second (i : Nat) (hi : i+1≤10) :
      chordNormSq (step site i+step site (i+1))=value (lag 2) := by
    have sum : step site i+step site (i+1)=point site (i+2)-point site i := by
      unfold step
      ring
    rw [sum]
    exact interval hinj observed (by decide) (by omega)
  have third (i : Nat) (hi : i+2≤10) :
      chordNormSq (step site i+step site (i+1)+step site (i+2))=value (lag 3) := by
    have sum : step site i+step site (i+1)+step site (i+2)=point site (i+3)-point site i := by
      unfold step
      ring
    rw [sum]
    exact interval hinj observed (by decide) (by omega)
  have positive : 0<value (lag 1) := by
    rw [← first 0 (by decide)]
    exact chordNormSq_pos (sub_ne_zero.mpr (distinct hinj (by decide) (by decide) (by decide)))
  have nonzero (i : Nat) (hpos : 0<i) (bound : i≤11) : displacement (step site) i≠0 := by
    rw [partial]
    exact sub_ne_zero.mpr (distinct hinj (by omega) (by decide) (by omega))
  have fromZero (i : Nat) (hpos : 0<i) (bound : i≤11) :
      chordNormSq (displacement (step site) i)=value (lag i) := by
    rw [partial]
    simpa only [Nat.zero_add] using interval hinj observed (i:=0) (k:=i) hpos (by omega)
  have wraps (i j : Nat) (hip : 0<i) (hib : i≤11) (hjp : 0<j) (hjb : j≤11)
      (same : lag i=lag j) : chordNormSq (displacement (step site) i)=chordNormSq (displacement (step site) j) :=
    (fromZero i hip hib).trans ((congrArg value same).trans (fromZero j hjp hjb).symm)
  obtain ⟨W,q,hW,hq,h1,shape⟩ := twelve_punctured_orbit (step site) _ _ _ positive
    first second third (nonzero 2 (by decide) (by decide)) (nonzero 9 (by decide) (by decide))
    (wraps 10 3 (by decide) (by decide) (by decide) (by decide) (by decide))
    (wraps 8 5 (by decide) (by decide) (by decide) (by decide) (by decide))
    (wraps 11 2 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine ⟨W,q,hW,hq,h1,?_⟩
  intro i hi
  have e := shape i hi
  rw [partial] at e
  linear_combination e

/-- The orbit coordinates parametrize every original site, in both directions. -/
theorem site_range (site : Fin 12 → ℂ) (hinj : Function.Injective site) (value : Nat → ℝ)
    (observed : ∀ a b, a≠b → chordNormSq (site a-site b)=value (hue a b)) :
    ∃ C W q : ℂ, W≠0 ∧ q^13=1 ∧ q≠1 ∧
      Set.range site=Set.range (fun i : Fin 12 => C+W*q^i.val) := by
  obtain ⟨W,q,hW,hq,h1,shape⟩ := from_word site hinj value observed
  let C := point site 0-W
  have at_index (i : Fin 12) : site (walk i)=C+W*q^i.val := by
    have coord := shape i.val (by omega)
    have index : reduce i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    change site (walk (reduce i.val))=point site 0+W*(q^i.val-1) at coord
    rw [index] at coord
    dsimp [C]
    linear_combination coord
  refine ⟨C,W,q,hW,hq,h1,?_⟩
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨i,hi⟩ := walk_covers a
    exact ⟨i,(at_index i).symm.trans (congrArg site hi)⟩
  · rintro ⟨i,rfl⟩
    exact ⟨walk i,at_index i⟩

end Erdos132.PuncturedWord
#print axioms Erdos132.PuncturedWord.same_catalogue_word
#print axioms Erdos132.PuncturedWord.walk_injective
#print axioms Erdos132.PuncturedWord.walk_covers
#print axioms Erdos132.PuncturedWord.site_range
#print axioms Erdos132.PuncturedWord.lag_table
#print axioms Erdos132.PuncturedWord.from_word
