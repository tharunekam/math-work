prelude
import RamseyParameterDescent

namespace Erdos77Blocks

open Erdos77Binary (Cube total)
open Erdos77BinarySwitch (sum_add)
open Erdos77CycleGap (bit)
open Erdos77Harris (truth holds population)
open Erdos77ExtensionRows (Table Mask size Monochrome Has Avoid extend wordRow admissible)

/-- A full forbidden clique in the extension that meets both old anchor
blocks. The new vertex, when present, belongs to neither old block. -/
def Crossing (n : Nat) (g : Table) (a : Mask) (c : Bool) (k : Nat) (x : Mask) : Prop :=
  ∃s : Mask,size (n+1) s=k ∧ Monochrome (n+1) (extend g n x) c s ∧
    (∃i,i<n ∧ s i=true ∧ a i=true) ∧ (∃j,j<n ∧ s j=true ∧ a j=false)

private theorem all_in_other (n : Nat) (a s : Mask) (c : Bool)
    (empty : ¬∃i,i<n ∧ s i=true ∧ a i=c) : ∀i,i<n → s i=true → a i=(!c) := by
  intro i hi si
  have diff : a i≠c := fun e => empty ⟨i,hi,si,e⟩
  cases c <;> cases eq : a i <;> simp_all

theorem classify_forbidden (n : Nat) (g : Table) (a : Mask) (c : Bool) (k : Nat) (x : Mask)
    (bad : Has (n+1) (extend g n x) c k) :
    BlockHas n g a true c k x ∨ BlockHas n g a false c k x ∨ Crossing n g a c k x := by
  obtain ⟨s,sz,mono⟩:=bad
  by_cases red : ∃i,i<n ∧ s i=true ∧ a i=true
  · by_cases blue : ∃i,i<n ∧ s i=true ∧ a i=false
    · exact Or.inr (Or.inr ⟨s,sz,mono,red,blue⟩)
    · exact Or.inl ⟨s,sz,mono,all_in_other n a s false blue⟩
  · exact Or.inr (Or.inl ⟨s,sz,mono,all_in_other n a s true red⟩)

private theorem own_color_in_anchor (n : Nat) (g : Table) (a x : Mask) (c : Bool) (k : Nat)
    (hit : BlockHas n g a c c k x) : Has (n+1) (extend g n a) c k := by
  obtain ⟨s,sz,mono,part⟩:=hit
  refine ⟨s,sz,?_⟩
  intro i hi j hj si sj
  by_cases top : i=n
  · subst i
    simpa [extend] using part j hj sj
  · simpa [extend,top] using mono i hi j hj si sj

private theorem crossing_has (n : Nat) (g : Table) (a x : Mask) (c : Bool) (k : Nat) :
    Crossing n g a c k x → Has (n+1) (extend g n x) c k :=
  fun ⟨s,sz,mono,_,_⟩ => ⟨s,sz,mono⟩

/-- Given both smaller-parameter losses, crossing cliques are exactly
the obstructions left to a feasible extension of the entire graph. -/
theorem crossing_criterion (n r b : Nat) (g : Table) (a x : Mask)
    (anchor : Avoid (n+1) (extend g n a) (r+2) (b+2))
    (redSafe : ¬BlockHas n g a false true (r+2) x)
    (blueSafe : ¬BlockHas n g a true false (b+2) x) :
    Avoid (n+1) (extend g n x) (r+2) (b+2) ↔
      ¬(Crossing n g a true (r+2) x ∨ Crossing n g a false (b+2) x) := by
  constructor
  · intro good
    rintro (red|blue)
    · exact good.1 (crossing_has n g a x true _ red)
    · exact good.2 (crossing_has n g a x false _ blue)
  · intro no
    constructor
    · intro bad
      rcases classify_forbidden n g a true _ x bad with hr|hb|cross
      · exact anchor.1 (own_color_in_anchor n g a x true _ hr)
      · exact redSafe hb
      · exact no (Or.inl cross)
    · intro bad
      rcases classify_forbidden n g a false _ x bad with hr|hb|cross
      · exact blueSafe hr
      · exact anchor.2 (own_color_in_anchor n g a x false _ hb)
      · exact no (Or.inr cross)

noncomputable def spill (n r b : Nat) (g : Table) (a : Mask) (x : Cube n) : Bool :=
  (loss n g a true (r+1) (b+2) x && loss n g a false (b+1) (r+2) x) &&
    truth (Crossing n g a true (r+2) (wordRow n x) ∨ Crossing n g a false (b+2) (wordRow n x))

/-- Exact identity. Full feasible star density equals the product of
the two induced lower-parameter losses minus the measured density of
blockwise acceptable words with at least one crossing forbidden clique. -/
theorem parameter_descent_exact (n r b : Nat) (g : Table) (a : Mask)
    (threshold : ∀G : Table, Has (n+2) G true (r+2) ∨ Has (n+2) G false (b+2))
    (anchor : Avoid (n+1) (extend g n a) (r+2) (b+2)) :
    (2:Int)^n*(population n (admissible n r b g)+population n (spill n r b g a))=
      (population n (safe n g a true (b+2))-population n (lowerAvoid n g a true (r+1) (b+2)))*
      (population n (safe n g a false (r+2))-population n (lowerAvoid n g a false (b+1) (r+2))) := by
  let P:=loss n g a true (r+1) (b+2)
  let Q:=loss n g a false (b+1) (r+2)
  have loc (side : Bool) (p q : Nat) : On n a side (loss n g a side p q) := by
    intro x y eq
    apply congrArg truth
    exact propext (and_congr (block_has_congr n g a side side p _ _ eq)
      (not_congr (block_has_congr n g a side (!side) q _ _ eq)))
  have point (x : Cube n) : bit (admissible n r b g x)+bit (spill n r b g a x)=bit (P x && Q x) := by
    let X:=wordRow n x
    let bad:=Crossing n g a true (r+2) X ∨ Crossing n g a false (b+2) X
    have feasible : admissible n r b g x=true ↔ Avoid (n+1) (extend g n X) (r+2) (b+2) := by
      unfold admissible
      split <;> simp_all [X]
    by_cases good : Avoid (n+1) (extend g n X) (r+2) (b+2)
    · have both:=restricted_descent n r b g a X threshold anchor good
      have px : P x=true := (holds _).mpr both.1
      have qx : Q x=true := (holds _).mpr both.2
      have neg : ¬bad := (crossing_criterion n r b g a X anchor both.2.2 both.1.2).mp good
      have no : truth bad=false := by simp [truth,neg]
      change bit (admissible n r b g x)+bit ((P x && Q x) && truth bad)=bit (P x && Q x)
      rw [feasible.mpr good,px,qx,no]
      decide
    · have wo : admissible n r b g x=false := by cases e : admissible n r b g x <;> simp_all
      change bit (admissible n r b g x)+bit ((P x && Q x) && truth bad)=bit (P x && Q x)
      cases both : (P x && Q x) with
      | false => rw [wo,Bool.false_and]; decide
      | true =>
        obtain ⟨px,qx⟩:=Bool.and_eq_true_iff.mp both
        have b₁:(¬BlockHas n g a true false (b+2) X) := ((holds _).mp px).2
        have b₂:(¬BlockHas n g a false true (r+2) X) := ((holds _).mp qx).2
        have hit : bad := Classical.byContradiction (fun h => good ((crossing_criterion n r b g a X anchor b₂ b₁).mpr h))
        rw [wo,(holds _).mpr hit]
        decide
  have splitMass : population n (admissible n r b g)+population n (spill n r b g a)=population n (fun x => P x && Q x) := by
    change total n _+total n _=total n _
    rw [←sum_add]
    exact congrArg (total n) (funext point)
  rw [splitMass,independent_blocks n a P Q (loc true _ _) (loc false _ _)]
  simp only [P,Q,loss_population]

end Erdos77Blocks

#print axioms Erdos77Blocks.classify_forbidden
#print axioms Erdos77Blocks.crossing_criterion
#print axioms Erdos77Blocks.parameter_descent_exact
