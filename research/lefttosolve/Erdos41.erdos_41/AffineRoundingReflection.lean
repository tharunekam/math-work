module
prelude
public import RoundedDilation

@[expose] public section
namespace Erdos41.AffineRoundingReflection

/-- An affine dilation with a possibly site-dependent numerator offset. -/
def site (p q : Nat) (offset : Nat → Nat) (x : Nat) := (p*x+offset x)/q

private theorem total (p q : Nat) (offset : Nat → Nat) (xs : List Nat) :
    q*(xs.map (site p q offset)).sum+
      (xs.map (fun x => (p*x+offset x)%q)).sum =
    p*xs.sum+(xs.map offset).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have split := Nat.mod_add_div (p*x+offset x) q
    simp only [List.map_cons,List.sum_cons,Nat.mul_add,site] at ih ⊢
    omega

private theorem limits (g : Nat → Nat) (l w : Nat) (xs : List Nat)
    (h : ∀x∈xs,l≤g x ∧ g x≤l+w) :
    xs.length*l≤(xs.map g).sum ∧ (xs.map g).sum≤xs.length*(l+w) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hy⟩ := h x (by simp)
    obtain ⟨ht,hu⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
    omega

/-- At fixed order h, offset oscillation w costs at most h*w in the numerator.
A common intercept incurs zero oscillation, irrespective of its size. -/
theorem reflect_sum (p q h l w : Nat) (offset : Nat → Nat) (positive : 0<q)
    (sep : h*((q-1)+w)<p) (range : ∀x,l≤offset x ∧ offset x≤l+w)
    (xs ys : List Nat) (lx : xs.length=h) (ly : ys.length=h)
    (eq : (xs.map (site p q offset)).sum=(ys.map (site p q offset)).sum) :
    xs.sum=ys.sum := by
  let rem := fun x => (p*x+offset x)%q
  have bounded : ∀x,0≤rem x ∧ rem x≤0+(q-1) := by
    intro x
    have := Nat.mod_lt (p*x+offset x) positive
    dsimp [rem]
    omega
  have u := total p q offset xs
  have v := total p q offset ys
  have ur := (limits rem 0 (q-1) xs (fun x _ => bounded x)).2
  have vr := (limits rem 0 (q-1) ys (fun x _ => bounded x)).2
  have ux := limits offset l w xs (fun x _ => range x)
  have vy := limits offset l w ys (fun x _ => range x)
  dsimp [rem] at ur vr
  rw [eq] at u
  simp only [lx,ly,Nat.zero_add,Nat.mul_add] at ur vr ux vy sep
  have step {a b : Nat} (lt : a<b) : p*a+p≤p*b := by
    simpa only [Nat.mul_add,Nat.mul_one] using Nat.mul_le_mul_left p (show a+1≤b by omega)
  cases Nat.lt_trichotomy xs.sum ys.sum with
  | inl smaller => have s := step smaller; omega
  | inr larger =>
    rcases larger with same|greater
    · exact same
    · have s := step greater; omega

/-- Common-intercept rational rounding preserves unordered sums of h terms
on a B_h input, including repetitions. -/
theorem no_new_collision (p q h c : Nat) (positive : 0<q)
    (sep : h*(q-1)<p) (P : Nat → Prop) (unique : RoundedDilation.Ordinary h P)
    (xs ys : List Nat) (hx : ∀x∈xs,P x) (hy : ∀y∈ys,P y)
    (lx : xs.length=h) (ly : ys.length=h)
    (eq : (xs.map (site p q (fun _ => c))).sum=(ys.map (site p q (fun _ => c))).sum) :
    xs.Perm ys :=
  unique xs ys hx hy lx ly (reflect_sum p q h c 0 (fun _ => c) positive
    (by simpa using sep) (by simp) xs ys lx ly eq)

end Erdos41.AffineRoundingReflection
#print axioms Erdos41.AffineRoundingReflection.reflect_sum
#print axioms Erdos41.AffineRoundingReflection.no_new_collision
