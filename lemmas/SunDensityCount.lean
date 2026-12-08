import SunDensityMap

/-! Finite counting and lower-density transfer for the two explicit affine images. -/
namespace SunDensityCount

/-- A uniform linear lower bound on the number of distinct admissible integers
in every sufficiently long initial interval. -/
def PositiveLowerDensity (P : Nat → Prop) : Prop :=
  ∃ C start : Nat, 0 < C ∧ ∀ N ≥ start, ∃ xs : List Nat,
    xs.Nodup ∧ (∀ x ∈ xs, x ≤ N ∧ P x) ∧ N ≤ C*xs.length

private theorem mapped {xs : List Nat} {f : Nat → Nat} {Q : Nat → Prop}
    (unique : xs.Nodup) (inj : ∀ a b, f a = f b → a=b)
    (ok : ∀ a ∈ xs, Q (f a)) :
    (xs.map f).Nodup ∧ (∀ y ∈ xs.map f, Q y) := by
  constructor
  · exact List.pairwise_map.mpr (unique.imp (fun {a b} hab eqn => hab (inj a b eqn)))
  · intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    exact ok a ha

/-- One of two injective maps carries at least half of any list into Q. -/
theorem finite_transfer {P Q : Nat → Prop} {f g : Nat → Nat} (xs : List Nat)
    (unique : xs.Nodup) (good : ∀ x ∈ xs, P x)
    (finj : ∀ a b, f a = f b → a=b) (ginj : ∀ a b, g a = g b → a=b)
    (images : ∀ x, P x → Q (f x) ∨ Q (g x)) :
    ∃ ys : List Nat, ys.Nodup ∧ (∀ y ∈ ys, Q y) ∧ xs.length ≤ 2*ys.length := by
  classical
  let first (x : Nat) := decide (Q (f x))
  let last (x : Nat) := !(first x)
  have sz := (List.filter_append_perm first xs).length_eq
  change (xs.filter first ++ xs.filter last).length = xs.length at sz
  rw [List.length_append] at sz
  by_cases bigger : (xs.filter last).length ≤ (xs.filter first).length
  · refine ⟨(xs.filter first).map f, ?_, ?_, by simp only [List.length_map]; omega⟩
    all_goals
      have z := mapped (List.Pairwise.filter first unique) finj
        (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
      first | exact z.1 | exact z.2
  · have hg (x) (hx : x ∈ xs.filter last) : Q (g x) := by
      have mem := List.mem_filter.mp hx
      rcases images x (good x mem.1) with p | p
      · simp [last, first, p] at mem
      · exact p
    have z := mapped (List.Pairwise.filter last unique) ginj hg
    exact ⟨_, z.1, z.2, by simp only [List.length_map]; omega⟩

/-- Scale a finite-count transfer to a statement of positive lower density. -/
theorem transfer_density {P Q : Nat → Prop} {A c : Nat}
    (scale : 0<A) (source : PositiveLowerDensity P)
    (step : ∀ X (xs : List Nat), xs.Nodup → (∀ x ∈ xs, x ≤ X ∧ P x) →
      ∃ ys : List Nat, ys.Nodup ∧ (∀ y ∈ ys, y ≤ A*X+c ∧ Q y) ∧ xs.length ≤ 2*ys.length) :
    PositiveLowerDensity Q := by
  obtain ⟨C, start, cp, hd⟩ := source
  refine ⟨4*A*C, max (A*start+c) (2*(A+c)), by repeat apply Nat.mul_pos <;> omega, ?_⟩
  intro N large
  let X := (N-c)/A
  have lo := Nat.le_trans (Nat.le_max_left _ _) large
  have hi := Nat.le_trans (Nat.le_max_right _ _) large
  have hx : start ≤ X := (Nat.le_div_iff_mul_le scale).mpr (by rw [Nat.mul_comm]; omega)
  obtain ⟨xs, distinct, entries, many⟩ := hd X hx
  obtain ⟨ys, nodup, members, count⟩ := step X xs distinct entries
  have rem := Nat.mod_lt (N-c) scale
  have division := Nat.div_add_mod (N-c) A
  change A*X + (N-c)%A = N-c at division
  have lower : N ≤ 2*(A*X) := by omega
  refine ⟨ys, nodup, (fun y hy => ⟨by have := (members y hy).1; omega, (members y hy).2⟩), ?_⟩
  calc
    N ≤ 2*(A*X) := lower
    _ ≤ 2*(A*(C*xs.length)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left A many)
    _ ≤ 2*(A*(C*(2*ys.length))) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left A (Nat.mul_le_mul_left C count))
    _ = 4*A*C*ys.length := by rw [show (4:Nat)=2*2 by decide]; ac_rfl

def SquareExponentSource (m : Nat) : Prop := ∃ x y t : Nat, m=x^2+y^2+2^(t^2)

/-- Pan and Zhang's positive lower density for SquareExponentSource implies
positive lower density with the prescribed first square in its dyadic class. -/
theorem prescribed_first (source : PositiveLowerDensity SquareExponentSource) (r s : Nat) :
    PositiveLowerDensity (fun n => SunDensityMap.WithFirstSquare s n ∧ n%2^r=s^2%2^r) := by
  apply transfer_density (A := 4^(r+1)) (c := s^2) (Nat.pow_pos (by decide)) source
  intro X xs nodup entries
  let f (m : Nat) := 4^r*(4*m)+s^2
  let g (m : Nat) := 4^r*(2*m)+s^2
  have p : 0 < 4^r := Nat.pow_pos (by decide)
  have inj (a b : Nat) (h : f a = f b) : a=b := by
    have eqn := Nat.mul_left_cancel p (Nat.add_right_cancel h)
    omega
  have inj' (a b : Nat) (h : g a = g b) : a=b := by
    have eqn := Nat.mul_left_cancel p (Nat.add_right_cancel h)
    omega
  apply finite_transfer xs nodup entries inj inj'
  rintro m ⟨hm,x,y,t,h⟩
  obtain ⟨n, repr, residue, bound, hf | hg⟩ :=
    SunDensityMap.image_with_first_square ⟨x,y,t^2,h⟩ hm r s
  · subst n
    exact Or.inl ⟨bound,repr,residue⟩
  · subst n
    exact Or.inr ⟨bound,repr,residue⟩

end SunDensityCount
