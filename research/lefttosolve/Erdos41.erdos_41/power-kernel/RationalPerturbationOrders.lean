module
prelude
public import RationalPerturbationTails
public import RationalPowerPerturbation

@[expose] public section
namespace Erdos41.RationalPerturbationOrders
open RationalPowerOrder RationalPerturbationBounds RationalFloorOrder

private theorem floor_approx (p q s r E first : Nat) (a : Nat → Nat)
    (hq : 0<q) (fits : Fits p q s r E first a) (n : Nat) (large : first≤n) :
    r*a n≤s*term p q n+(E+s) ∧ s*term p q n≤r*a n+(E+s) := by
  have qr : 0<q^n := Nat.pow_pos hq
  have e := fits n large
  have lo : term p q n*q^n≤p^n := Nat.div_mul_le_self ..
  have hi : p^n≤(term p q n+1)*q^n := Nat.le_of_lt ((Nat.div_lt_iff_lt_mul qr).mp (Nat.lt_succ_self _))
  have ulo := Nat.mul_le_mul_left s lo
  have uhi := Nat.mul_le_mul_left s hi
  constructor
  · apply Nat.le_of_mul_le_mul_right _ qr
    calc
      _ ≤ s*p^n+E*q^n := e.1
      _ ≤ s*((term p q n+1)*q^n)+E*q^n := Nat.add_le_add_right uhi _
      _ = _ := by simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_assoc]; ac_rfl
  · apply Nat.le_of_mul_le_mul_right _ qr
    calc
      _ = s*(term p q n*q^n) := Nat.mul_assoc ..
      _ ≤ s*p^n := ulo
      _ ≤ r*a n*q^n+E*q^n := e.2
      _ ≤ _ := by rw [Nat.add_mul,Nat.add_mul]; omega

private theorem unscale (r u v b : Nat) (hr : 0<r) (bound : r*u≤r*v+b) : u≤v+b := by
  have lift := Nat.le_mul_of_pos_left b hr
  have bigger : r*u≤r*(v+b) := by rw [Nat.mul_add]; omega
  exact Nat.le_of_mul_le_mul_left bigger hr

/-- Above the first forbidden order, recurrence defects in a fixed finite
integer interval force two disjoint exact sums on every tail. -/
theorem impossible (p q s r E first : Nat) (a : Nat → Nat) (hq : 0<q) (hp : q<p)
    (hs : 0<s) (hr : 0<r) (fits : Fits p q s r E first a) (m : Nat) :
    ¬ BH (p+q) (tail a m) := by
  let C:=E+s
  let start:=max first ((q*q)*(2*C+1))
  apply bounded_defect_excludes a p q (s*p+(p+q)*C) start (by omega) _ _ m
  · have step (i : Nat) (hi : start≤i) : a i<a (i+1) := by
      have infimum : first≤i := Nat.le_trans (Nat.le_max_left ..) hi
      have x:=floor_approx p q s r E first a hq fits i infimum
      have y:=floor_approx p q s r E first a hq fits (i+1) (by omega)
      have gap:=RationalPowerPerturbation.gap p q i (2*C+1) hq hp
        (Nat.le_trans (Nat.le_max_right ..) hi)
      have sg:=Nat.mul_le_mul_left s gap
      have ef:=Nat.le_mul_of_pos_left (2*C+1) hs
      rw [Nat.mul_add] at sg
      have lt : r*a i<r*a (i+1) := by dsimp [C] at *; omega
      exact Nat.lt_of_mul_lt_mul_left lt
    intro i j hi lt
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases same : i=j
      · subst j; exact step i hi
      · exact Nat.lt_trans (ih (by omega)) (step j (by omega))
  · intro i hi
    have infimum : first≤i := Nat.le_trans (Nat.le_max_left ..) hi
    have x:=floor_approx p q s r E first a hq fits i infimum
    have y:=floor_approx p q s r E first a hq fits (i+1) (by omega)
    have z:=recurrence_defect p q i hq hp
    have x₁:=Nat.mul_le_mul_left p x.1
    have x₂:=Nat.mul_le_mul_left p x.2
    have y₁:=Nat.mul_le_mul_left q y.1
    have y₂:=Nat.mul_le_mul_left q y.2
    have z₁:=Nat.mul_le_mul_left s z.1
    have z₂:=Nat.mul_le_mul_left s z.2
    have swap (u v w : Nat) : u*(v*w)=v*(u*w) := by ac_rfl
    rw [Nat.mul_add,swap p r,swap p s] at x₁
    rw [Nat.mul_add,swap p r,swap p s] at x₂
    rw [Nat.mul_add,swap q r,swap q s] at y₁
    rw [Nat.mul_add,swap q r,swap q s] at y₂
    rw [Nat.mul_add] at z₁ z₂
    constructor <;> apply unscale r _ _ _ hr <;> dsimp [C] <;> rw [Nat.add_mul] <;> omega

theorem downward (P : Nat → Prop) (t : Nat) (inP : P t) (h k : Nat) (le : k≤h)
    (bh : BH h P) : BH k P := by
  intro xs ys px py lx ly same
  let fill := List.replicate (h-k) t
  have supported (a : Nat) (ha : a∈fill) : P a := (List.eq_of_mem_replicate ha) ▸ inP
  apply (List.perm_append_left_iff fill).mp
  apply bh
  · intro a ha; exact (List.mem_append.mp ha).elim (supported a) (px a)
  · intro a ha; exact (List.mem_append.mp ha).elim (supported a) (py a)
  · simp [fill,lx]; omega
  · simp [fill,ly]; omega
  · simp [same]

/-- The sharp eventual order of every bounded perturbation of a positive
rational multiple of a rational exponential depends only on its reduced ratio. -/
theorem classification (p q s r E first h : Nat) (a : Nat → Nat) (hq : 0<q) (hp : q<p)
    (co : Nat.gcd p q=1) (hs : 0<s) (hr : 0<r) (fits : Fits p q s r E first a) :
    (∃ m, BH h (tail a m)) ↔ h<p+q := by
  constructor
  · rintro ⟨m,good⟩
    by_cases small : h<p+q
    · exact small
    · have hm : tail a m (a m) := ⟨m,Nat.le_refl _,rfl⟩
      exact False.elim (impossible p q s r E first a hq hp hs hr fits m
        (downward (tail a m) (a m) hm h (p+q) (by omega) good))
  · exact fun small => ⟨_,RationalPerturbationTails.below p q s r E first h a hq hp co hs small fits⟩

end Erdos41.RationalPerturbationOrders
#print axioms Erdos41.RationalPerturbationOrders.impossible
#print axioms Erdos41.RationalPerturbationOrders.classification
