module
public import RedSpokeTrial
public section
namespace Erdos132.NinePhysicalTally
open Erdos132.RedMask Erdos132.NineSpokeWeight

def ordinary (p : Profile) : Counts := ⟨p.a,p.b,p.c⟩
def total (p : Profile) : Nat := p.a+p.b+p.c+p.blue+p.red
def exceptions (p : Profile) : Nat := p.blue+p.red
def deficit (p : Profile) : Nat := (10-p.a)+(10-p.b)+(10-p.c)

def Heavy (old x : Profile) (w : Counts) : Prop :=
  exceptions (joined old x)≤6 ∧ deficit (joined old x)≤8 ∧
    level w (ordinary old)≤score w (ordinary x)

def MaskHeavy (old x : Profile) (w : Counts) : Prop :=
  old.blue+old.red+x.red≤6 ∧ level w (ordinary old)≤(7-x.red)*largest w

def MaskPartner (old first second : Profile) : Prop :=
  exceptions (joined old first)+second.red≤6 ∧ deficit (joined old first)≤(7-second.red)+1

private theorem last_sum (e : Nat) : (unit e).a+(unit e).b+(unit e).c≤1 := by
  by_cases a : e=0
  · simp [a,unit]
  by_cases b : e=1
  · simp [b,unit]
  by_cases c : e=2
  · simp [c,unit]
  · simp [unit,a,b,c]

theorem score_bound (w : Counts) (x : Profile) (mass : total x=7) :
    score w (ordinary x)≤(7-x.red)*largest w := by
  have a := Nat.mul_le_mul_right x.a (Nat.le_max_left w.a (max w.b w.c))
  have b := Nat.mul_le_mul_right x.b ((Nat.le_max_left w.b w.c).trans (Nat.le_max_right w.a (max w.b w.c)))
  have c := Nat.mul_le_mul_right x.c ((Nat.le_max_right w.b w.c).trans (Nat.le_max_right w.a (max w.b w.c)))
  have bound : x.a+x.b+x.c≤7-x.red := by unfold total at mass; omega
  calc
    score w (ordinary x) ≤ largest w*x.a+largest w*x.b+largest w*x.c := by
      unfold score ordinary largest
      omega
    _ = largest w*(x.a+x.b+x.c) := by simp only [Nat.mul_add]
    _ ≤ largest w*(7-x.red) := Nat.mul_le_mul_left _ bound
    _ = _ := Nat.mul_comm _ _

/-- Frequency conservation on a seven-site chart supplies *all* numerical
guards of the high and partner branches, including both mask cutoffs. -/
theorem side (w : Counts) (o x y : Profile) (e : Nat) (mx : total x=7) (my : total y=7)
    (a : 10≤o.a+x.a+y.a+(unit e).a) (b : 10≤o.b+x.b+y.b+(unit e).b)
    (c : 10≤o.c+x.c+y.c+(unit e).c)
    (rare : o.blue+o.red+x.blue+x.red+y.blue+y.red≤6)
    (high : level w (ordinary o)≤score w (ordinary x)) :
    Heavy o x w ∧ MaskHeavy o x w ∧ MaskPartner o x y := by
  have tail := last_sum e
  have raw := my
  unfold total at raw
  have bounded : deficit (joined o x)≤(7-y.red)+1 := by
    unfold deficit joined
    omega
  have short : deficit (joined o x)≤8 := by omega
  refine ⟨⟨?_,short,high⟩,⟨?_,high.trans (score_bound w x mx)⟩,⟨?_,bounded⟩⟩ <;>
    simp only [exceptions,joined] <;> omega

theorem choose (w : Counts) (o x y : Profile) (e : Nat) (mx : total x=7) (my : total y=7)
    (a : 10≤o.a+x.a+y.a+(unit e).a) (b : 10≤o.b+x.b+y.b+(unit e).b)
    (c : 10≤o.c+x.c+y.c+(unit e).c)
    (rare : o.blue+o.red+x.blue+x.red+y.blue+y.red≤6) :
    (Heavy o x w ∧ MaskHeavy o x w ∧ MaskPartner o x y) ∨
    (Heavy o y w ∧ MaskHeavy o y w ∧ MaskPartner o y x) := by
  rcases one_high w (ordinary o) (ordinary x) (ordinary y) e a b c with h|h
  · exact Or.inl (side w o x y e mx my a b c rare h)
  · exact Or.inr (side w o y x e my mx (by omega) (by omega) (by omega) (by omega) h)

private theorem mass_list (xs : List Nat) (small : ∀i∈xs,i<5) : total (profile xs)=xs.length := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    have bound := small i (List.mem_cons_self ..)
    have rest := ih (fun j mem => small j (List.mem_cons_of_mem _ mem))
    have five : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    simp only [total,profile] at rest
    rcases five with rfl|rfl|rfl|rfl|rfl <;>
      simp [total,profile,List.count_cons] <;> omega

theorem radial_mass (n w : Nat) : total (radialProfile n w)=n := by
  have h := mass_list ((List.range n).map fun j => (digit5 w j).val) (fun i mem => by
    obtain ⟨j,_,eq⟩ := List.mem_map.mp mem
    exact eq ▸ (digit5 w j).isLt)
  simpa only [radialProfile,List.length_map,List.length_range] using h

end Erdos132.NinePhysicalTally
#print axioms Erdos132.NinePhysicalTally.score_bound
#print axioms Erdos132.NinePhysicalTally.choose
#print axioms Erdos132.NinePhysicalTally.radial_mass
