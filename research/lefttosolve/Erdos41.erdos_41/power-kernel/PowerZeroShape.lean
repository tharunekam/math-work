module
prelude
public import ThreeHalvesZero

@[expose] public section
namespace Erdos41.PowerZeroShape
open ThreeHalvesZero

private theorem shift_weight (D j e : Nat) (je : j≤e) (eD : e≤D) :
    w D e=3^j*w (D-j) (e-j) := by
  have p : 3^e=3^j*3^(e-j) := by rw [←Nat.pow_add]; congr 1 <;> omega
  have d : (D-j)-(e-j)=D-e := by omega
  simp only [w,d,p,Nat.mul_assoc]

private theorem shift_sum (D j : Nat) (xs : List Nat)
    (range : ∀ x∈xs, j≤x ∧ x≤D) :
    (xs.map (w D)).sum =
    3^j*(((xs.map (fun e => e-j)).map (w (D-j))).sum) := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
    have b := range e (by simp)
    have rest := ih (fun x hx => range x (List.mem_cons_of_mem e hx))
    simp only [List.map_cons,List.sum_cons,Nat.mul_add,shift_weight D j e b.1 b.2,rest]

private theorem restore (xs : List Nat) (j : Nat) (above : ∀ x∈xs, j≤x) :
    (xs.map (fun e => e-j)).map (fun t => j+t)=xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have h := above a (by simp)
    have r := ih (fun x hx => above x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons,r,show j+(a-j)=a by omega]

private theorem at_minimum (D j : Nat) (xs ys : List Nat)
    (minL : j∈xs) (xl : ∀ e∈xs, j≤e ∧ e≤D) (yr : ∀ e∈ys, j<e ∧ e≤D)
    (lx : xs.length≤3) (ly : ys.length≤3)
    (zero : (xs.map (w D)).sum=(ys.map (w D)).sum) :
    xs=[j,j,j] ∧ ys=[j+1,j+1] := by
  have yl (e : Nat) (he : e∈ys) : j≤e ∧ e≤D := ⟨Nat.le_of_lt (yr e he).1,(yr e he).2⟩
  rw [shift_sum D j xs xl,shift_sum D j ys yl] at zero
  have norm := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3)) zero
  have least : 0∈xs.map (fun e => e-j) := List.mem_map.mpr ⟨j,minL,by simp⟩
  have other (v : Nat) (hv : v∈ys.map (fun e => e-j)) : 0<v ∧ v≤D-j := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
    have bRange := yr b hb
    omega
  obtain ⟨l,r⟩ := reduced_zero (D-j) _ _ least other (by simpa using lx) (by simpa using ly) norm
  have left := restore xs j (fun e he => (xl e he).1)
  have right := restore ys j (fun e he => (yl e he).1)
  rw [l] at left
  rw [r] at right
  exact ⟨by simpa using left.symm,by simpa using right.symm⟩

theorem shapes (D : Nat) (xs ys : List Nat) (nonempty : xs++ys≠[])
    (bounded : ∀ x∈xs++ys, x≤D) (disjoint : ∀ x∈xs, x∉ys)
    (lx : xs.length≤3) (ly : ys.length≤3)
    (zero : (xs.map (w D)).sum=(ys.map (w D)).sum) :
    ∃ j, (xs=[j,j,j] ∧ ys=[j+1,j+1]) ∨ (ys=[j,j,j] ∧ xs=[j+1,j+1]) := by
  let j := (xs++ys).min nonempty
  have hj : j∈xs++ys := List.min_mem nonempty
  have lower (x : Nat) (hx : x∈xs++ys) : j≤x := List.min_le_of_mem hx
  have lb (x : Nat) (hx : x∈xs) := lower x (List.mem_append_left ys hx)
  have rb (x : Nat) (hx : x∈ys) := lower x (List.mem_append_right xs hx)
  have lu (x : Nat) (hx : x∈xs) := bounded x (List.mem_append_left ys hx)
  have ru (x : Nat) (hx : x∈ys) := bounded x (List.mem_append_right xs hx)
  refine ⟨j,?_⟩
  rcases List.mem_append.mp hj with l|r
  · left
    apply at_minimum D j xs ys l (fun e h => ⟨lb e h,lu e h⟩) _ lx ly zero
    intro e he
    have neq : j≠e := fun eq => disjoint j l (eq ▸ he)
    exact ⟨by have := rb e he; omega,ru e he⟩
  · right
    apply at_minimum D j ys xs r (fun e h => ⟨rb e h,ru e h⟩) _ ly lx zero.symm
    intro e he
    have neq : j≠e := fun eq => disjoint e he (eq ▸ r)
    exact ⟨by have := lb e he; omega,lu e he⟩

private theorem cannot_complete (j : Nat) (a b : List Nat)
    (budget : ([j,j,j]++a).length≤3)
    (same : ([j,j,j]++a).length=([j+1,j+1]++b).length)
    (large : ∀ t∈b, 2≤floorValue t)
    (rounded : (([j,j,j]++a).map floorValue).sum=(([j+1,j+1]++b).map floorValue).sum) : False := by
  have la : a.length=0 := by simpa using budget
  have lb : b.length=1 := by simp at same; omega
  have ea : a=[] := List.length_eq_zero_iff.mp la
  subst a
  cases b with
  | nil => simp at lb
  | cons h rest =>
    have hr : rest=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at lb; omega)
    subst rest
    have impossible := floor_excludes j (floorValue h) (large h (by simp))
    simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.add_zero] at rounded
    apply impossible
    omega

/-- After cancellation of common exponents, any nonempty raw subrelation
inside a hypothetical equality of rounded triples is impossible. Prefixes
and their residual terms can be taken in any order. -/
theorem no_zero (D : Nat) (xs ys a b : List Nat) (nonempty : xs++ys≠[])
    (bounded : ∀ x∈xs++ys, x≤D) (disjoint : ∀ x∈xs, x∉ys)
    (budget : (xs++a).length≤3) (same : (xs++a).length=(ys++b).length)
    (large : ∀ t∈a++b, 2≤floorValue t)
    (rounded : ((xs++a).map floorValue).sum=((ys++b).map floorValue).sum) :
    (xs.map (w D)).sum≠(ys.map (w D)).sum := by
  intro zero
  have lx : xs.length≤3 := by simp only [List.length_append] at budget; omega
  have ly : ys.length≤3 := by simp only [List.length_append] at same budget; omega
  obtain ⟨j,cases⟩ := shapes D xs ys nonempty bounded disjoint lx ly zero
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact cannot_complete j a b budget same (fun t ht => large t (List.mem_append_right a ht)) rounded
  · exact cannot_complete j b a (by omega) same.symm (fun t ht => large t (List.mem_append_left b ht)) rounded.symm

end Erdos41.PowerZeroShape
#print axioms Erdos41.PowerZeroShape.no_zero
