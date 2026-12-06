module

public import LeastGap98
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

public section
namespace A154258.ShiftDifference

private theorem odd_linear_index (i : Nat) : Odd (Nat.fib (3*i+2)) := by
  induction i with
  | zero => exact ⟨0,rfl⟩
  | succ i ih =>
    obtain ⟨u,hu⟩ := ih
    let n := 3*i+2
    have h : Nat.fib (n+2)=Nat.fib n+Nat.fib (n+1) := Nat.fib_add_two
    have hh : Nat.fib ((n+1)+2)=Nat.fib (n+1)+Nat.fib ((n+1)+1) := Nat.fib_add_two
    refine ⟨u+Nat.fib (n+1),?_⟩
    rw [show 3*(i+1)+2=(n+1)+2 by dsimp [n]; omega,hh]
    change Nat.fib n = _ at hu
    change Nat.fib (n+1) + Nat.fib (n+2) = _
    rw [h]
    omega

private theorem shift_between_squares (s t : Nat) (ht : 2≤t) (st : s≤t) :
    Nat.fib t^2≤shift s t ∧ shift s t<Nat.fib (t+1)^2 := by
  have below := Nat.fib_mono st
  have step := Nat.fib_lt_fib_succ ht
  have upper := Nat.pow_le_pow_left (show Nat.fib t+1≤Nat.fib (t+1) by omega) 2
  have width : Nat.fib t^2+Nat.fib t<(Nat.fib t+1)^2 := by ring_nf; omega
  dsimp [shift]
  omega

private abbrev Grid (q : Nat) := Fin q × Fin q
private def lin {q : Nat} (x : Grid q) := 3*x.1.val+2
private def sq {q : Nat} (x : Grid q) := 3*q+x.2.val+2
private def point {q : Nat} (x : Grid q) := shift (lin x) (sq x)

private theorem point_eligible {q : Nat} (x : Grid q) : Eligible (lin x) (sq x) :=
  ⟨by dsimp [lin]; omega,by dsimp [sq]; omega,Or.inl (odd_linear_index x.1.val)⟩

private theorem grid_bounds {q : Nat} (x : Grid q) :
    Nat.fib (sq x)^2≤point x ∧ point x<Nat.fib (sq x+1)^2 := by
  apply shift_between_squares
  · dsimp [sq]; omega
  · have h := x.1.isLt
    dsimp [lin,sq]; omega

private theorem point_injective (q : Nat) : Function.Injective (@point q) := by
  intro x y eq
  have separate {a b : Grid q} (lt : sq a<sq b) : point a<point b := by
    have h := Nat.fib_mono (show sq a+1≤sq b by omega)
    exact Nat.lt_of_lt_of_le (grid_bounds a).2
      (Nat.le_trans (Nat.pow_le_pow_left h 2) (grid_bounds b).1)
  have st : sq x=sq y := by
    rcases lt_trichotomy (sq x) (sq y) with h|h|h
    · have w := separate h; omega
    · exact h
    · have w := separate h; omega
  have first : Nat.fib (lin x)=Nat.fib (lin y) := by
    dsimp [point,shift] at eq
    rw [st] at eq
    omega
  have a : 3*x.1.val=3*y.1.val := Nat.fib_add_two_strictMono.injective first
  apply Prod.ext
  · apply Fin.ext; omega
  · apply Fin.ext; dsimp [sq] at st; omega

private theorem point_upper {q : Nat} (x : Grid q) : point x<Nat.fib (4*q+2)^2 := by
  have h := x.2.isLt
  have ix : sq x+1≤4*q+2 := by dsimp [sq]; omega
  exact Nat.lt_of_lt_of_le (grid_bounds x).2 (Nat.pow_le_pow_left (Nat.fib_mono ix) 2)

private theorem collide {q d : Nat} {x y : Grid q} (lt : point x<point y)
    (res : Nat.ModEq d (point x) (point y)) :
    ∃ k, 0<k ∧ k*d<Nat.fib (4*q+2)^2 ∧ Attained (k*d) := by
  obtain ⟨k,eq⟩ := res.dvd'
  have delta : point y-point x=k*d := eq.trans (Nat.mul_comm d k)
  have positive : 0<k := by
    by_contra! h
    have hz : k=0 := by omega
    rw [hz,Nat.zero_mul] at delta
    omega
  have upper := point_upper y
  refine ⟨k,positive,by omega,lin x,sq x,lin y,sq y,point_eligible x,point_eligible y,?_⟩
  apply Or.inl
  change point x+k*d=point y
  omega

/-- Every spacing below q squared has a positive attained multiple strictly below
F_(4q+2) squared. The witnesses come from a rectangle of q squared admissible shifts. -/
theorem short_attained_multiple (q d : Nat) (hd : 0<d) (small : d<q^2) :
    ∃ k, 0<k ∧ k*d<Nat.fib (4*q+2)^2 ∧ Attained (k*d) := by
  let residue (x : Grid q) : Fin d := ⟨point x%d,Nat.mod_lt _ hd⟩
  have card : Fintype.card (Fin d)<Fintype.card (Grid q) := by
    simpa only [Grid,Fintype.card_prod,Fintype.card_fin,pow_two] using small
  obtain ⟨x,y,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt residue card
  have res : Nat.ModEq d (point x) (point y) := congrArg Fin.val same
  have diff : point x≠point y := fun h => ne (point_injective q h)
  rcases lt_or_gt_of_ne diff with h|h
  · exact collide h res
  · exact collide h res.symm

private theorem fib_le_pow_two (n : Nat) : Nat.fib n≤2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ a =>
      have eq : Nat.fib (a+2)=Nat.fib a+Nat.fib (a+1) := Nat.fib_add_two
      have mono := Nat.fib_mono (show a≤a+1 by omega)
      change Nat.fib (a+2) ≤ 2^((a+1)+1)
      rw [eq,Nat.pow_succ,Nat.mul_two]
      exact Nat.add_le_add (Nat.le_trans mono ih) ih

/-- If every pair of terms for this length is disjoint in all translates then the
spacing is at least q squared as soon as L reaches 2^(8q+4). -/
theorem disjoint_spacing_lower (q d L : Nat) (hd : 0<d) (long : 2^(8*q+4)≤L)
    (good : ∀ k, 0<k → k≤L → ¬SharesOddPrime (k*d)) : q^2≤d := by
  by_contra! small
  obtain ⟨k,pos,bound,att⟩ := short_attained_multiple q d hd small
  have fib := Nat.pow_le_pow_left (fib_le_pow_two (4*q+2)) 2
  have exponent : (2^(4*q+2))^2=2^(8*q+4) := by rw [←Nat.pow_mul]; congr 1; omega
  rw [exponent] at fib
  have le : k≤k*d := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left k (show 1≤d by omega)
  exact good k pos (by omega) ((shares_iff_attained _).mpr att)

/-- Adding the q squared distinct legal shifts to separated offsets gives disjoint
sets of natural numbers. This bounds the density of any such collection of offsets. -/
theorem disjoint_offset_packing (q H : Nat) (A : Finset Nat) (bound : ∀ a∈A, a≤H)
    (sep : ∀ {a b}, a∈A → b∈A → a<b → ¬Attained (b-a)) :
    A.card*q^2 ≤ H+Nat.fib (4*q+2)^2 := by
  classical
  let V := A ×ˢ (Finset.univ : Finset (Grid q))
  let value (z : Nat × Grid q) := z.1+point z.2
  have conflict {x y : Nat × Grid q} (hx : x.1∈A) (hy : y.1∈A)
      (lt : x.1<y.1) (eq : value x=value y) : False := by
    apply sep hx hy lt
    refine ⟨lin y.2,sq y.2,lin x.2,sq x.2,point_eligible y.2,point_eligible x.2,Or.inl ?_⟩
    change point y.2+(y.1-x.1)=point x.2
    dsimp [value] at eq
    omega
  have inj : Set.InjOn value (↑V) := by
    intro x hx y hy eq
    have ax := (Finset.mem_product.mp hx).1
    have ay := (Finset.mem_product.mp hy).1
    have offsets : x.1=y.1 := by
      rcases lt_trichotomy x.1 y.1 with h|h|h
      · exact (conflict ax ay h eq).elim
      · exact h
      · exact (conflict ay ax h eq.symm).elim
    have point_eq : point x.2=point y.2 := by dsimp [value] at eq; omega
    exact Prod.ext offsets (point_injective q point_eq)
  have sub : V.image value ⊆ Finset.range (H+Nat.fib (4*q+2)^2) := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    have a := bound w.1 (Finset.mem_product.mp hw).1
    have b := point_upper w.2
    exact Finset.mem_range.mpr (by dsimp [value]; omega)
  have count := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj,Finset.card_range] at count
  simpa [V,Grid,pow_two] using count

/-- Taking a power-of-two scale yields an upper bound of order H/(log H)^2
on the number of mutually separated offsets up to H. -/
theorem disjoint_offset_density_bound (q H : Nat) (A : Finset Nat)
    (long : 2^(8*q+4)≤H) (bound : ∀ a∈A, a≤H)
    (sep : ∀ {a b}, a∈A → b∈A → a<b → ¬Attained (b-a)) :
    A.card*q^2 ≤ 2*H := by
  have a := disjoint_offset_packing q H A bound sep
  have fib := Nat.pow_le_pow_left (fib_le_pow_two (4*q+2)) 2
  have exponent : (2^(4*q+2))^2=2^(8*q+4) := by rw [←Nat.pow_mul]; congr 1; omega
  rw [exponent] at fib
  omega

#print axioms disjoint_offset_packing
#print axioms disjoint_offset_density_bound

#print axioms short_attained_multiple
#print axioms disjoint_spacing_lower

end A154258.ShiftDifference
