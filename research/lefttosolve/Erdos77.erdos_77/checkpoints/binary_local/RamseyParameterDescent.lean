prelude
import RamseyIndependentBlocks

namespace Erdos77Blocks

open Erdos77Binary (Cube total)
open Erdos77BinarySwitch (sum_add)
open Erdos77CycleGap (bit)
open Erdos77Harris (truth holds population population_le)
open Erdos77ExtensionRows (Table Mask size size_congr Monochrome Has Avoid extend critical_pair wordRow admissible)

/-- A clique in the extension induced by the new vertex and the old
vertices in one color part of the anchor. Edges use the actual old graph. -/
def BlockHas (n : Nat) (g : Table) (a : Mask) (side color : Bool) (k : Nat) (x : Mask) : Prop :=
  ∃s : Mask,size (n+1) s=k ∧ Monochrome (n+1) (extend g n x) color s ∧
    ∀i,i<n → s i=true → a i=side

theorem block_has_congr (n : Nat) (g : Table) (a : Mask) (side color : Bool) (k : Nat) (x y : Mask)
    (same : ∀i,i<n → a i=side → x i=y i) :
    BlockHas n g a side color k x ↔ BlockHas n g a side color k y := by
  have forward (u v : Mask) (eq : ∀i,i<n → a i=side → u i=v i) :
      BlockHas n g a side color k u → BlockHas n g a side color k v := by
    rintro ⟨s,sz,mono,part⟩
    refine ⟨s,sz,?_,part⟩
    intro i hi j hj si sj
    by_cases top : i=n
    · subst i
      have h:=mono n hi j hj si sj
      simpa only [extend,if_pos rfl,eq j hj (part j hj sj)] using h
    · simpa only [extend,if_neg top] using mono i hi j hj si sj
  exact ⟨forward x y same,forward y x (fun i hi p => (same i hi p).symm)⟩

private theorem lift_witness (n k : Nat) (g : Table) (a x s : Mask) (c : Bool)
    (sz : size n s=k) (mono : Monochrome n g c s)
    (part : ∀i,i<n → s i=true → a i=c ∧ x i=c) : BlockHas n g a c c (k+1) x := by
  let t (i : Nat):=if i=n then true else s i
  have old : size n t=size n s := size_congr (fun i hi => by simp [t,Nat.ne_of_lt hi])
  have tn : t n=true := if_pos rfl
  refine ⟨t,?_,?_,?_⟩
  · simp [size,old,sz,tn]
  · intro i hi j hj ti tj
    have jn : j<n := by omega
    have sj : s j=true := by simpa [t,Nat.ne_of_lt jn] using tj
    by_cases top : i=n
    · subst i
      simpa [extend] using (part j hj sj).2
    · have si : s i=true := by simpa [t,top] using ti
      simpa [extend,top] using mono i (by omega) j hj si sj
  · intro i hi ti
    exact (part i hi (by simpa [t,Nat.ne_of_lt hi] using ti)).1

private theorem safe_in_part (n k : Nat) (g : Table) (a x : Mask) (c e : Bool)
    (h : ¬Has (n+1) (extend g n x) e k) : ¬BlockHas n g a c e k x :=
  fun ⟨s,sz,mono,_⟩ => h ⟨s,sz,mono⟩

/-- The two restricted extensions each fail the smaller Ramsey parameter
on their own side and retain avoidance of the other forbidden clique. -/
theorem restricted_descent (n r b : Nat) (g : Table) (a x : Mask)
    (threshold : ∀G : Table, Has (n+2) G true (r+2) ∨ Has (n+2) G false (b+2))
    (anchor : Avoid (n+1) (extend g n a) (r+2) (b+2))
    (row : Avoid (n+1) (extend g n x) (r+2) (b+2)) :
    (BlockHas n g a true true (r+1) x ∧ ¬BlockHas n g a true false (b+2) x) ∧
    (BlockHas n g a false false (b+1) x ∧ ¬BlockHas n g a false true (r+2) x) := by
  obtain ⟨⟨s,rs,sm,sx⟩,⟨t,bt,tm,tx⟩⟩:=critical_pair n r b g a x threshold anchor row
  exact ⟨⟨lift_witness n r g a x s true rs sm sx,safe_in_part n _ g a x true false row.2⟩,
    ⟨lift_witness n b g a x t false bt tm tx,safe_in_part n _ g a x false true row.1⟩⟩

noncomputable def safe (n : Nat) (g : Table) (a : Mask) (c : Bool) (q : Nat) (x : Cube n) :=
  truth (¬BlockHas n g a c (!c) q (wordRow n x))

noncomputable def lowerAvoid (n : Nat) (g : Table) (a : Mask) (c : Bool) (p q : Nat) (x : Cube n) :=
  truth (¬BlockHas n g a c c p (wordRow n x) ∧ ¬BlockHas n g a c (!c) q (wordRow n x))

noncomputable def loss (n : Nat) (g : Table) (a : Mask) (c : Bool) (p q : Nat) (x : Cube n) :=
  truth (BlockHas n g a c c p (wordRow n x) ∧ ¬BlockHas n g a c (!c) q (wordRow n x))

private theorem loss_on (n : Nat) (g : Table) (a : Mask) (c : Bool) (p q : Nat) :
    On n a c (loss n g a c p q) := by
  intro x y eq
  apply congrArg truth
  apply propext
  exact and_congr (block_has_congr n g a c c p _ _ eq) (not_congr (block_has_congr n g a c (!c) q _ _ eq))

theorem loss_population (n : Nat) (g : Table) (a : Mask) (c : Bool) (p q : Nat) :
    population n (loss n g a c p q)=population n (safe n g a c q)-population n (lowerAvoid n g a c p q) := by
  have point (x : Cube n) : bit (loss n g a c p q x)+bit (lowerAvoid n g a c p q x)=bit (safe n g a c q x) := by
    by_cases own : BlockHas n g a c c p (wordRow n x) <;>
      by_cases opp : BlockHas n g a c (!c) q (wordRow n x) <;> simp [loss,lowerAvoid,safe,truth,bit,own,opp]
  have h : population n (loss n g a c p q)+population n (lowerAvoid n g a c p q)=population n (safe n g a c q) := by
    change total n _+total n _=total n _
    rw [←sum_add]
    exact congrArg (total n) (funext point)
  omega

/-- Near the Ramsey threshold the density of full feasible stars is at
most the product of two smaller-parameter extension losses in the two
induced anchor neighborhoods. Each loss subtracts actual two-color
avoiders from the extensions that were safe for the opposite color. -/
theorem parameter_descent_density (n r b : Nat) (g : Table) (a : Mask)
    (threshold : ∀G : Table, Has (n+2) G true (r+2) ∨ Has (n+2) G false (b+2))
    (anchor : Avoid (n+1) (extend g n a) (r+2) (b+2)) :
    (2:Int)^n*population n (admissible n r b g)≤
      (population n (safe n g a true (b+2))-population n (lowerAvoid n g a true (r+1) (b+2)))*
      (population n (safe n g a false (r+2))-population n (lowerAvoid n g a false (b+1) (r+2))) := by
  let P:=loss n g a true (r+1) (b+2)
  let Q:=loss n g a false (b+1) (r+2)
  have cover : population n (admissible n r b g)≤population n (fun x => P x && Q x) := by
    apply population_le
    intro x hx
    have row : Avoid (n+1) (extend g n (wordRow n x)) (r+2) (b+2) := by
      unfold admissible at hx
      split at hx
      · assumption
      · contradiction
    have h:=restricted_descent n r b g a _ threshold anchor row
    exact Bool.and_eq_true_iff.mpr ⟨(holds _).mpr h.1,(holds _).mpr h.2⟩
  have factor:=independent_blocks n a P Q (loss_on n g a true _ _) (loss_on n g a false _ _)
  have power : 0<(2:Int)^n := Int.pow_pos (by decide)
  have h:=Int.mul_le_mul_of_nonneg_left cover (Int.le_of_lt power)
  rw [factor] at h
  simpa only [P,Q,loss_population] using h

end Erdos77Blocks

#print axioms Erdos77Blocks.block_has_congr
#print axioms Erdos77Blocks.restricted_descent
#print axioms Erdos77Blocks.loss_population
#print axioms Erdos77Blocks.parameter_descent_density
