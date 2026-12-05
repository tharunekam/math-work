import FirstZeroCatalogue
import ZeroCatalogue

/-! Apply both exact twelve-shape exclusions, in either physical parity of the original 278 cells. -/
namespace Green17FirstZero
open Green17Embed12 Green17Embed12.Catalogue

private theorem listed (numeric : ∀j : Nat,1≤j → j≤17 → (source j true).Unsat)
    (g : Nat → Bool) (loc : Local g) (cap : population g 139≤12)
    (left : g 0=true) (last : g 138=false) :
    ∃p∈[Green17ZeroShape0.points,Green17ZeroShape2.points],Identifies g p := by
  rcases first_site_catalogue numeric g loc cap left last with h|h
  · exact ⟨Green17ZeroShape0.points,by simp,h⟩
  · exact ⟨Green17ZeroShape2.points,by simp,h⟩

theorem original_first_red_parities
    (numeric : ∀j : Nat,1≤j → j≤17 → (source j true).Unsat)
    (f : Nat → Bool) (m : Coloring f) (endEven : f 276=false) (endOdd : f 277=false) :
    (f 0=true → 13≤population (half f 0) 139) ∧
    (f 1=true → 13≤population (half f 1) 139) := by
  constructor
  · intro front
    apply Nat.le_of_not_gt
    intro small
    obtain ⟨p,member,shape⟩:=listed numeric (half f 0) (half_local f m 0 (by decide)) (by omega) front endEven
    exact (Green17ZeroCatalogue.both_original_orientations p member).1 f m
      (by simpa only [Pinned,Identifies,half,Nat.add_zero] using shape)
  · intro front
    apply Nat.le_of_not_gt
    intro small
    obtain ⟨p,member,shape⟩:=listed numeric (half f 1) (half_local f m 1 (by decide)) (by omega) front endOdd
    apply (Green17ZeroCatalogue.both_original_orientations p member).2 (reflect f) (reflect_model f m)
    apply mirror_pinned
    intro i room
    simpa only [mirror_mem p i room,half] using shape i room

private theorem count_compat (g : Nat → Bool) (n : Nat) :
    Green17Embed12.Catalogue.population g n=population g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Green17Embed12.Catalogue.population,population,ih]

theorem original_lower_by_front (numeric : ∀j : Nat,1≤j → j≤17 → (source j true).Unsat)
    (f : Nat → Bool) (m : Coloring f) (endEven : f 276=false) (endOdd : f 277=false)
    (e12 : 12≤population (half f 0) 139) (o12 : 12≤population (half f 1) 139) :
    24+(if f 0 then 1 else 0)+(if f 1 then 1 else 0)≤population f 278 := by
  have lower:=original_first_red_parities numeric f m endEven endOdd
  have count:=pair_count f 139
  simp only [count_compat] at count
  change population f 278=population (half f 0) 139+population (half f 1) 139 at count
  cases a:f 0 <;> cases b:f 1 <;> simp_all <;> omega

#print axioms original_first_red_parities
#print axioms original_lower_by_front
end Green17FirstZero
