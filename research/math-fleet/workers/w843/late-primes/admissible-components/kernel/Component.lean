import Std

/-! Sound local rules for bounding the diameter of admissible tuples with bounded adjacent gaps. -/

namespace Fleet687.Component

def Walk (gap : Nat) (x : Nat) : List Nat → Prop
  | [] => True
  | y :: ys => x < y ∧ y-x ≤ gap ∧ Walk gap y ys

/-- For each specified modulus the entire tuple avoids at least one residue. -/
def Admissible (primes points : List Nat) : Prop :=
  ∀ p ∈ primes, ∃ r : Fin p, ∀ x ∈ points, x%p ≠ r.val

/-- Every increasing admissible tuple inside this support has the required diameter. -/
def Bounded (primes : List Nat) (gap diameter : Nat) (support : List Nat) : Prop :=
  ∀ x xs, Walk gap x xs → (∀ n ∈ x :: xs, n ∈ support) → Admissible primes (x :: xs) →
    ∀ n ∈ x :: xs, n-x ≤ diameter

theorem bounded_interval {primes support : List Nat} {gap diameter lo : Nat}
    (bounds : ∀ n ∈ support, lo ≤ n ∧ n ≤ lo+diameter) :
    Bounded primes gap diameter support := by
  intro x xs _ in_support _ n hn
  have left := (bounds x (in_support x (by simp))).1
  have right := (bounds n (in_support n hn)).2
  omega

theorem bounded_residues {primes support : List Nat} {gap diameter p : Nat} (hp : p ∈ primes)
    (children : ∀ r : Fin p, Bounded primes gap diameter (support.filter (fun n => n%p != r.val))) :
    Bounded primes gap diameter support := by
  intro x xs walk inside admissible
  obtain ⟨r, missing⟩ := admissible p hp
  apply children r x xs walk ?_ admissible
  intro n hn
  simp only [List.mem_filter, bne_iff_ne]
  exact ⟨inside n hn, missing n hn⟩

private theorem side_of_gap {gap cut x : Nat} {xs : List Nat} (walk : Walk gap x xs)
    (separated : ∀ n ∈ x :: xs, n ≤ cut ∨ cut+gap < n) :
    ∀ n ∈ x :: xs, (x ≤ cut → n ≤ cut) ∧ (cut < x → cut < n) := by
  induction xs generalizing x with
  | nil =>
    intro n hn
    have e : n=x := by simpa using hn
    subst n
    exact ⟨id,id⟩
  | cons y ys ih =>
    obtain ⟨xy,short,tail⟩ := walk
    have sy := separated y (by simp)
    have preserve : (x ≤ cut → y ≤ cut) ∧ (cut < x → cut < y) := by
      constructor <;> intro hx <;> omega
    have rest := ih tail (fun z hz => separated z (List.mem_cons_of_mem x hz))
    intro n hn
    rcases List.mem_cons.mp hn with e | hm
    · subst n
      exact ⟨id,id⟩
    · exact ⟨fun h => (rest n hm).1 (preserve.1 h), fun h => (rest n hm).2 (preserve.2 h)⟩

theorem bounded_cut {primes support : List Nat} {gap diameter cut : Nat}
    (separated : ∀ n ∈ support, n ≤ cut ∨ cut+gap < n)
    (left : Bounded primes gap diameter (support.filter (fun n => decide (n ≤ cut))))
    (right : Bounded primes gap diameter (support.filter (fun n => decide (cut < n)))) :
    Bounded primes gap diameter support := by
  intro x xs walk inside admissible
  have side := side_of_gap walk (fun n hn => separated n (inside n hn))
  by_cases hx : x ≤ cut
  · apply left x xs walk ?_ admissible
    intro n hn
    exact List.mem_filter.mpr ⟨inside n hn, decide_eq_true ((side n hn).1 hx)⟩
  · apply right x xs walk ?_ admissible
    intro n hn
    exact List.mem_filter.mpr ⟨inside n hn, decide_eq_true ((side n hn).2 (by omega))⟩

private theorem bounded_subset {primes smaller larger : List Nat} {gap diameter : Nat}
    (bound : Bounded primes gap diameter larger) (inclusion : ∀ n ∈ smaller, n ∈ larger) :
    Bounded primes gap diameter smaller := by
  intro x xs walk inside adm
  exact bound x xs walk (fun n hn => inclusion n (inside n hn)) adm

/-- Each leaf supplies ordered diameter bands and their population in the support.
The kernel visits each support point once during this final cover check. -/
def bandsCover (gap diameter : Nat) : Nat → List (Nat × Nat × Nat) → List Nat → Bool
  | _, [], support => support.isEmpty
  | floor, (lo, hi, count) :: bands, support =>
      (decide (floor ≤ lo ∧ lo ≤ hi ∧ hi ≤ lo + diameter) &&
       (support.take count).all (fun n => decide (lo ≤ n ∧ n ≤ hi))) &&
      bandsCover gap diameter (hi+gap+1) bands (support.drop count)

private theorem bands_sound {primes : List Nat} {gap diameter floor : Nat}
    {bands : List (Nat × Nat × Nat)} {support : List Nat}
    (accepted : bandsCover gap diameter floor bands support = true) :
    (∀ n ∈ support, floor ≤ n) ∧ Bounded primes gap diameter support := by
  induction bands generalizing floor support with
  | nil =>
    cases support with
    | nil =>
      refine ⟨by simp, ?_⟩
      intro x xs _ inside
      have impossible := inside x (by simp)
      simp at impossible
    | cons n ns => simp [bandsCover] at accepted
  | cons band bands ih =>
    obtain ⟨lo, hi, count⟩ := band
    simp only [bandsCover, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at accepted
    obtain ⟨floor_le, ordered, fits⟩ := accepted.1.1
    have left_range := accepted.1.2
    have right := ih accepted.2
    have part (n : Nat) (hn : n ∈ support) :
        n ∈ support.take count ∨ n ∈ support.drop count := by
      apply List.mem_append.mp
      simpa only [List.take_append_drop] using hn
    constructor
    · intro n hn
      rcases part n hn with left | tail
      · exact Nat.le_trans floor_le (left_range n left).1
      · have hb := right.1 n tail
        omega
    · apply bounded_cut (cut := hi)
      · intro n hn
        rcases part n hn with left | tail
        · exact Or.inl (left_range n left).2
        · have h := right.1 n tail
          exact Or.inr (by omega)
      · apply bounded_subset (larger := support.take count)
        · exact bounded_interval (lo := lo)
            (fun n hn => ⟨(left_range n hn).1, Nat.le_trans (left_range n hn).2 fits⟩)
        · intro n hn
          simp only [List.mem_filter, decide_eq_true_eq] at hn
          rcases part n hn.1 with left | tail
          · exact left
          · have impossible := right.1 n tail
            omega
      · apply bounded_subset right.2
        intro n hn
        simp only [List.mem_filter, decide_eq_true_eq] at hn
        rcases part n hn.1 with left | tail
        · have impossible := (left_range n left).2
          omega
        · exact tail

/-- A certificate records modulus choices, cuts at gaps, and final separated diameter bands. -/
inductive Certificate where
  | bands (intervals : List (Nat × Nat × Nat))
  | cut (point : Nat) (left right : Certificate)
  | residue (p : Nat) (children : List Certificate)
deriving Inhabited

def check (primes : List Nat) (gap diameter : Nat) : Nat → Certificate → List Nat → Bool
  | 0, _, _ => false
  | _ + 1, .bands bands, support => bandsCover gap diameter 0 bands support
  | fuel + 1, .cut c l r, support =>
      (support.all (fun n => decide (n ≤ c ∨ c + gap < n)) &&
       check primes gap diameter fuel l (support.filter (fun n => decide (n ≤ c)))) &&
      check primes gap diameter fuel r (support.filter (fun n => decide (c < n)))
  | fuel + 1, .residue p children, support =>
      (decide (p ∈ primes) && decide (children.length = p)) &&
      (List.range p).all (fun i => check primes gap diameter fuel children[i]!
        (support.filter (fun n => n % p != i)))

theorem sound {primes support : List Nat} {gap diameter fuel : Nat} {cert : Certificate}
    (h : check primes gap diameter fuel cert support = true) :
    Bounded primes gap diameter support := by
  induction fuel generalizing cert support with
  | zero => simp [check] at h
  | succ fuel ih =>
    cases cert with
    | bands intervals => exact (bands_sound h).2
    | cut c l r =>
      simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
      exact bounded_cut h.1.1 (ih h.1.2) (ih h.2)
    | residue p children =>
      simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
      exact bounded_residues h.1.1 (fun r => ih (h.2 r.val (List.mem_range.mpr r.isLt)))

/-- A tuple also avoids a residue for every odd composite modulus greater than one. -/
def AvoidsOdd (points : List Nat) : Prop :=
  ∀ p : Nat, 1 < p → p % 2 = 1 → ∃ r : Fin p, ∀ x ∈ points, x % p ≠ r.val

/-- Check an explicit missing residue below the diameter threshold.
Above it, the point immediately beyond the normalized support supplies a missing residue. -/
def witnessCheck (d : Nat) (points omitted : List Nat) : Bool :=
  points.all (fun n => decide (n ≤ d)) &&
    (List.range (d+2)).all (fun p =>
      if 1 < p ∧ p % 2 = 1 then
        decide (omitted[p]! < p) && points.all (fun n => n % p != omitted[p]!)
      else true)

theorem avoidsOdd_of_check {d : Nat} {points omitted : List Nat}
    (checked : witnessCheck d points omitted = true) : AvoidsOdd points := by
  simp only [witnessCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at checked
  intro p hp hodd
  by_cases small : p < d+2
  · have pass := checked.2 p (List.mem_range.mpr small)
    have valid : 1 < p ∧ p % 2 = 1 := ⟨hp, hodd⟩
    simp only [if_pos valid, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq, bne_iff_ne] at pass
    exact ⟨⟨_, pass.1⟩, pass.2⟩
  · have large : d+1 < p := by omega
    refine ⟨⟨d+1, large⟩, ?_⟩
    intro x hx
    have bound := checked.1 x hx
    change x % p ≠ d+1
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- Reflect the inductive adjacent-gap predicate without synthesizing a large decision instance. -/
def walkCheck (gap x : Nat) : List Nat → Bool
  | [] => true
  | y :: ys => decide (x < y ∧ y-x ≤ gap) && walkCheck gap y ys

theorem walk_of_check {gap x : Nat} {xs : List Nat}
    (h : walkCheck gap x xs = true) : Walk gap x xs := by
  induction xs generalizing x with
  | nil => trivial
  | cons y ys ih =>
    simp only [walkCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, ih h.2⟩

#print axioms avoidsOdd_of_check

/-- Translate a chain pointwise across a cut-free period. The embedding need preserve
only valid one-step jumps among the points in the original chain. -/
private theorem embed_walk {gap x : Nat} {xs : List Nat} {f : Nat → Nat}
    (walk : Walk gap x xs)
    (step : ∀ a ∈ x :: xs, ∀ b ∈ x :: xs, a < b → b-a ≤ gap → f b + a = b + f a) :
    Walk gap (f x) (xs.map f) ∧ ∀ n ∈ x :: xs, f n + x = n + f x := by
  induction xs generalizing x with
  | nil =>
    refine ⟨trivial, ?_⟩
    intro n hn
    have eq : n=x := by simpa using hn
    subst n
    omega
  | cons y ys ih =>
    obtain ⟨xy, near, rest⟩ := walk
    have eq := step x (by simp) y (by simp) xy near
    have desc := ih rest (fun a ha b hb => step a (List.mem_cons_of_mem x ha)
      b (List.mem_cons_of_mem x hb))
    refine ⟨⟨by omega, by omega, desc.1⟩, ?_⟩
    intro n hn
    rcases List.mem_cons.mp hn with h | h
    · subst n
      omega
    · have t := desc.2 n h
      omega

private theorem rotate_cancel {p : Nat} (pos : 0 < p) (a c : Nat) :
    ((a + (p - c%p)) + c) % p = a % p := by
  have neutral : ((p-c%p) + c) % p = 0 := by
    rw [← Nat.add_mod_mod (p-c%p) c p, Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt c pos)), Nat.mod_self]
  rw [Nat.add_assoc, Nat.add_mod a _ p, neutral, Nat.add_zero, Nat.mod_mod]

private theorem offset_cancel {a b c p : Nat} (pos : 0 < p)
    (same : (a+c)%p = (b+c)%p) : a%p = b%p := by
  have h := congrArg (fun t => (t + (p-c%p))%p) same
  simp only [Nat.mod_add_mod] at h
  have cancel (n : Nat) : (n + c + (p-c%p)) % p = n%p := by
    rw [Nat.add_assoc, Nat.add_comm c (p-c%p), ← Nat.add_assoc, rotate_cancel pos]
  exact (cancel a).symm.trans (h.trans (cancel b))

theorem bounded_embedding {primes support : List Nat} {gap diameter x : Nat} {xs : List Nat}
    (bound : Bounded primes gap diameter support) (walk : Walk gap x xs)
    (adm : Admissible primes (x::xs)) (f : Nat → Nat)
    (inside : ∀ n ∈ x :: xs, f n ∈ support)
    (step : ∀ a ∈ x :: xs, ∀ b ∈ x :: xs, a < b → b-a ≤ gap → f b + a = b + f a) :
    ∀ n ∈ x :: xs, n-x ≤ diameter := by
  obtain ⟨mapped, affine⟩ := embed_walk walk step
  have key : Admissible primes ((x::xs).map f) := by
    intro p hp
    obtain ⟨r, missing⟩ := adm p hp
    have pos : 0 < p := Nat.zero_lt_of_lt r.isLt
    refine ⟨⟨(r.val + f x + (p-x%p))%p, Nat.mod_lt _ pos⟩, ?_⟩
    intro m hm
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hm
    intro same
    have eq := congrArg (fun t => (t+x)%p) same
    change (f n % p + x) % p = ((r.val + f x + (p-x%p))%p + x) % p at eq
    simp only [Nat.mod_add_mod] at eq
    rw [affine n hn, rotate_cancel pos] at eq
    exact missing n hn ((offset_cancel pos eq).trans (Nat.mod_eq_of_lt r.isLt))
  have in_support : ∀ m ∈ (x::xs).map f, m ∈ support := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hm
    exact inside n hn
  intro n hn
  have hi := bound (f x) (xs.map f) mapped in_support key (f n) (List.mem_map.mpr ⟨n,hn,rfl⟩)
  have aff := affine n hn
  omega

#print axioms bounded_embedding

theorem bounded_rotated {primes support : List Nat} {origin period gap diameter x : Nat} {xs : List Nat}
    (bound : Bounded primes gap diameter support) (walk : Walk gap x xs)
    (adm : Admissible primes (x::xs)) (translation : Nat)
    (inside : ∀ n ∈ x :: xs, origin + ((n+translation)%period) ∈ support)
    (barrier : ∀ n ∈ support, n+gap < origin+period) : ∀ n ∈ x::xs, n-x ≤ diameter := by
  apply bounded_embedding bound walk adm (fun n => origin + ((n+translation)%period)) inside
  intro a ha b _ ab near
  have edge := barrier _ (inside a ha)
  have near' : (a+translation)%period + (b-a) < period := by omega
  have eq : b+translation = (a+translation)+(b-a) := by omega
  rw [eq, ← Nat.mod_add_mod (a+translation) period (b-a), Nat.mod_eq_of_lt near']
  omega

theorem wheel_residue {p period origin translation n r : Nat} (divides : p ∣ period)
    (shift : (origin+translation)%p = (p-r)%p) (hr : r < p) (absent : n%p ≠ r) :
    (origin + (n+translation)%period) % p ≠ 0 := by
  have pos : p > 0 := by omega
  have eq : (origin + (n+translation)%period) % p = (n + (p-r)) % p := by
    calc
      _ = (origin + (n+translation))%p := by
        rw [Nat.add_mod origin ((n+translation)%period), Nat.mod_mod_of_dvd _ divides,
          ← Nat.add_mod]
      _ = (n + (origin+translation))%p := congrArg (fun t => t%p) (by omega)
      _ = (n + (p-r))%p := by
        rw [Nat.add_mod n (origin+translation), Nat.add_mod n (p-r), shift]
  rw [eq, ← Nat.mod_add_mod n p (p-r)]
  have rem := Nat.mod_lt n pos
  by_cases low : n%p < r
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · have h : n%p+(p-r) = p+(n%p-r) := by omega
    rw [h, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    omega

#print axioms bounded_rotated
#print axioms wheel_residue

#print axioms sound

#print axioms bounded_interval
#print axioms bounded_cut
#print axioms bounded_residues

end Fleet687.Component
