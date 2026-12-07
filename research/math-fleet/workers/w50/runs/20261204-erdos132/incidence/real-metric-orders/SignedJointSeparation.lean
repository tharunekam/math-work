import SignedJointGrid
import Mathlib.Data.Fintype.Card

open scoped ComplexConjugate Classical
namespace Erdos132.JointValuationSeparation
open SignedKrullLevel JointValuationDigits JointValuationGrid

variable {G : Type*} [LinearOrderedCommGroupWithZero G]
variable (v : Valuation ℂ G)

private theorem same_digit (e : ℂ) (ne : e≠0) (a b : ℂ) (ha : v a≤v e) (hb : v b≤v e) :
    displacement v e ne b hb=displacement v e ne a ha ↔ v (b-a)<v e := by
  have h := v.map_sub_le hb ha
  have eq : normalized v e ne (b-a) h=normalized v e ne b hb-normalized v e ne a ha := by
    apply Subtype.ext
    change (b-a)/e=b/e-a/e
    exact sub_div b a e
  have sub : displacement v e ne (b-a) h=displacement v e ne b hb-displacement v e ne a ha := by
    unfold displacement
    rw [eq,map_sub]
  rw [←sub_eq_zero,←sub,displacement_zero]

theorem first (e o a b : ℂ) (ne : e≠0) (ha : Fits v e (a-o)) (hb : Fits v e (b-o)) :
    (digits v e ne (b-o) hb).1=(digits v e ne (a-o) ha).1 ↔ v (b-a)<v e := by
  have cancel : (b-o)-(a-o)=b-a := by ring
  simpa only [digits,cancel] using same_digit v e ne (a-o) (b-o) ha.1 hb.1

theorem second (e o a b : ℂ) (ne : e≠0) (ha : Fits v e (a-o)) (hb : Fits v e (b-o)) :
    (digits v e ne (b-o) hb).2=(digits v e ne (a-o) ha).2 ↔ v (conj (b-a))<v (conj e) := by
  have cn : conj e≠0 := fun eq => ne ((starRingEnd ℂ).injective (eq.trans (map_zero _).symm))
  have h := same_digit v (conj e) cn (conj (a-o)) (conj (b-o)) ha.2 hb.2
  have cancel : conj (b-o)-conj (a-o)=conj (b-a) := by simp only [map_sub]; ring
  simpa only [digits,cancel] using h

theorem same_first_grade (e o a b : ℂ) (ha : Fits v e (a-o)) (hb : Fits v e (b-o))
    (minimum : v e≤v (b-a)) : v (b-a)=v e := by
  apply le_antisymm _ minimum
  have cancel : (b-o)-(a-o)=b-a := by ring
  simpa only [cancel] using v.map_sub_le hb.1 ha.1

/-- A repeated conjugate digit at the lexicographically first remaining
grade can occur only on an actual old distance. This explicitly allows
the horizontal vectors needed in the intermediate fourth-root argument. -/
theorem repeated_second (e o a b : ℂ) (ne : e≠0) (ha : Fits v e (a-o)) (hb : Fits v e (b-o))
    (D : ℝ) (first_minimum : v e≤v (b-a))
    (next : dist a b≠D→v (b-a)=v e→v (conj e)≤v (conj (b-a)))
    (equal : (digits v e ne (b-o) hb).2=(digits v e ne (a-o) ha).2) : dist a b=D := by
  by_contra nonold
  exact (not_lt_of_ge (next nonold (same_first_grade v e o a b ha hb first_minimum)))
    ((second v e o a b ne ha hb).mp equal)

theorem coordinates (F : Subfield (Residue v)) (e o : ℂ) (ne : e≠0) (T : Finset ℂ)
    (inside : ∀x∈T,region v F e x=region v F e o) :
    ∃X Y : ↥T→F,∀a : ↥T,∃h : Fits v e (a.val-o),
      ((X a:F):Residue v)=(digits v e ne (a.val-o) h).1 ∧
      ((Y a:F):Residue v)=(digits v e ne (a.val-o) h).2 := by
  classical
  have digits_exist (a : ↥T) := (mem_grid v F e (a.val-o) ne).mp
    ((region_eq v F e o a.val).mp (inside a.val a.property))
  choose fits hX hY using digits_exist
  exact ⟨fun a => ⟨_,hX a⟩,fun a => ⟨_,hY a⟩,fun a => ⟨fits a,rfl,rfl⟩⟩

/-- Coordinate separation allowing a repeated second digit only at actual
diameter edges. Both coordinates are actual residues in F and the first map
remains injective. -/
theorem with_horizontal (F : Subfield (Residue v)) (e o : ℂ) (ne : e≠0)
    (T : Finset ℂ) (D : ℝ) (inside : ∀x∈T,region v F e x=region v F e o)
    (first_minimum : ∀a∈T,∀b∈T,b≠a→v e≤v (b-a))
    (next : ∀a∈T,∀b∈T,b≠a→dist a b≠D→v (b-a)=v e→v (conj e)≤v (conj (b-a))) :
    ∃X Y : ↥T→F,Function.Injective X ∧
      (∀a b : ↥T,Y b=Y a→b=a ∨ dist a.val b.val=D) ∧
      ∀a : ↥T,∃h : Fits v e (a.val-o),
        ((X a:F):Residue v)=(digits v e ne (a.val-o) h).1 ∧
        ((Y a:F):Residue v)=(digits v e ne (a.val-o) h).2 := by
  classical
  obtain ⟨X,Y,data⟩ := coordinates v F e o ne T inside
  refine ⟨X,Y,?_,?_,data⟩
  · intro b a eq
    by_contra distinct
    have ba : b.val≠a.val := fun h => distinct (Subtype.ext h)
    obtain ⟨fa,xa,_⟩ := data a
    obtain ⟨fb,xb,_⟩ := data b
    have h := first_minimum a.val a.property b.val b.property ba
    exact (not_lt_of_ge h) ((first v e o a.val b.val ne fa fb).mp
      (xb.symm.trans ((congrArg Subtype.val eq).trans xa)))
  · intro a b eq
    by_cases same : b=a
    · exact .inl same
    · have ba : b.val≠a.val := fun h => same (Subtype.ext h)
      obtain ⟨fa,_,ya⟩ := data a
      obtain ⟨fb,_,yb⟩ := data b
      exact .inr (repeated_second v e o a.val b.val ne fa fb D
        (first_minimum a.val a.property b.val b.property ba)
        (next a.val a.property b.val b.property ba)
        (yb.symm.trans ((congrArg Subtype.val eq).trans ya)))

theorem card_le (F : Subfield (Residue v)) [Fintype F] (e o : ℂ) (ne : e≠0)
    (T : Finset ℂ) (inside : ∀x∈T,region v F e x=region v F e o)
    (first_minimum : ∀a∈T,∀b∈T,b≠a→v e≤v (b-a)) : T.card≤Fintype.card F := by
  classical
  obtain ⟨X,_,data⟩ := coordinates v F e o ne T inside
  have inj : Function.Injective X := by
    intro b a eq
    by_contra distinct
    have ba : b.val≠a.val := fun h => distinct (Subtype.ext h)
    obtain ⟨fa,xa,_⟩ := data a
    obtain ⟨fb,xb,_⟩ := data b
    exact (not_lt_of_ge (first_minimum a.val a.property b.val b.property ba))
      ((first v e o a.val b.val ne fa fb).mp (xb.symm.trans ((congrArg Subtype.val eq).trans xa)))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective X inj

/-- Both coordinate maps of an actual deepest part are injective into the
chosen residue subfield. In particular each such part has at most |F| sites
when F is finite. The base site can be any fixed physical point in its coset. -/
theorem partial_permutation (F : Subfield (Residue v)) (e o : ℂ) (ne : e≠0)
    (T : Finset ℂ) (inside : ∀x∈T,region v F e x=region v F e o)
    (first_minimum : ∀a∈T,∀b∈T,b≠a→v e≤v (b-a))
    (second_minimum : ∀a∈T,∀b∈T,b≠a→v (b-a)=v e→v (conj e)≤v (conj (b-a))) :
    ∃X Y : ↥T→F,Function.Injective X ∧ Function.Injective Y ∧
      ∀a : ↥T,∃h : Fits v e (a.val-o),
        ((X a:F):Residue v)=(digits v e ne (a.val-o) h).1 ∧
        ((Y a:F):Residue v)=(digits v e ne (a.val-o) h).2 := by
  classical
  obtain ⟨X,Y,ix,old,data⟩ := with_horizontal v F e o ne T 0 inside first_minimum
    (fun a ma b mb ba _ grade => second_minimum a ma b mb ba grade)
  refine ⟨X,Y,ix,?_,data⟩
  intro b a eq
  rcases old a b eq with same|zero
  · exact same
  · exact Subtype.ext (dist_eq_zero.mp zero).symm

end Erdos132.JointValuationSeparation
#print axioms Erdos132.JointValuationSeparation.first
#print axioms Erdos132.JointValuationSeparation.second
#print axioms Erdos132.JointValuationSeparation.repeated_second
#print axioms Erdos132.JointValuationSeparation.partial_permutation
#print axioms Erdos132.JointValuationSeparation.with_horizontal
#print axioms Erdos132.JointValuationSeparation.card_le
