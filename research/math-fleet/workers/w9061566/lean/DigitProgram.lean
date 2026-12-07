import ConcreteBlock

namespace Erdos28.DigitProgram
open Erdos28.Rectangle

abbrev Rect := List (List Nat)

def words (B : Nat) : Rect → List Nat
  | [] => [0]
  | ds :: rest => ds.flatMap fun d => (words B rest).map fun y => d + B*y

theorem flatLength {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (h : ∀ x ∈ xs, (f x).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h x (by simp), ih (by intro y hy; exact h y (by simp [hy])), Nat.succ_mul]
    omega

theorem flatBound {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ n) : (xs.flatMap f).length ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have hx := h x (by simp)
    have ht := ih (by intro y hy; exact h y (by simp [hy]))
    omega

theorem consLen (B : Nat) (ds : List Nat) (rest : Rect) :
    (words B (ds :: rest)).length = ds.length * (words B rest).length := by
  apply flatLength
  simp

def Good (B : Nat) (ds : List Nat) := ds.Nodup ∧ ∀ d ∈ ds, d < B

def Adapter (B : Nat) := ∀ ds : List Nat, ds ≠ [] → Good B ds →
    ∃ b : Block B, b.size = ds.length ∧ ∀ d, b.accepts d ↔ d ∈ ds

theorem liftRect {B : Nat} (make : Adapter B) (R : Rect) (good : ∀ ds ∈ R, Good B ds) :
    words B R = [] ∨ ∃ bs : List (Block B),
      (words B R).length = size bs ∧ ∀ x, accepts bs x → x ∈ words B R := by
  induction R with
  | nil =>
    right
    exact ⟨[],rfl,by intro x hx; change x = 0 at hx; simp [words,hx]⟩
  | cons ds rest ih =>
    by_cases he : ds = []
    · left; simp [he,words]
    obtain h | ⟨bs,hs,ha⟩ := ih (by intro d hd; exact good d (by simp [hd]))
    · left; simp [words,h]
    obtain ⟨b,hb,hm⟩ := make ds he (good ds (by simp))
    right
    refine ⟨b::bs,?_,?_⟩
    · rw [consLen,hs,← hb]; rfl
    · rintro x ⟨d,y,_,hd,hy,rfl⟩
      apply List.mem_flatMap.mpr
      exact ⟨d,(hm d).mp hd,List.mem_map.mpr ⟨y,ha y hy,rfl⟩⟩

theorem oneBound {B M : Nat} (pos : 0 < B) (make : Adapter B) (R : Rect)
    (good : ∀ ds ∈ R, Good B ds) (A : Nat → Prop) (cap : Bounded A M)
    (sub : ∀ x ∈ words B R, A x) :
    (words B R).length ^ 2 ≤ (2*B-1)^M.log2*M := by
  obtain he | ⟨bs,hs,ha⟩ := liftRect make R good
  · simp [he]
  rw [hs]
  exact (rectangleBound pos bs A (by intro x hx; exact sub x (ha x hx)) cap).2.2

/-- A nondeterministic layered digit program. A transition lists the allowed
low block values for an ordered pair of adjacent states. The last transition
goes directly to acceptance. Empty transition lists are permitted. -/
inductive Program where
  | last (digits : Nat → List Nat)
  | step (digits : Nat → Nat → List Nat) (next : Program)

def layers : Program → Nat
  | .last _ => 0
  | .step _ p => layers p + 1

def valid (B : Nat) : Program → Prop
  | .last f => ∀ i, Good B (f i)
  | .step f p => (∀ i j, Good B (f i j)) ∧ valid B p

def runs (B W : Nat) : Program → Nat → Nat → Prop
  | .last f, i, x => x ∈ f i
  | .step f p, i, x =>
      ∃ j < W, ∃ d ∈ f i j, ∃ y, runs B W p j y ∧ x = d + B*y

def profiles (W : Nat) : Program → Nat → List Rect
  | .last f, i => [[f i]]
  | .step f p, i => (List.range W).flatMap fun j =>
      (profiles W p j).map fun R => f i j :: R

theorem profileCount (W : Nat) (p : Program) (i : Nat) :
    (profiles W p i).length = W ^ layers p := by
  induction p generalizing i with
  | last => simp [profiles,layers]
  | step f p ih =>
    change ((List.range W).flatMap _).length = W ^ (layers p + 1)
    rw [flatLength (n := W ^ layers p) (h := by simp [ih]),List.length_range,Nat.pow_succ,Nat.mul_comm]

theorem profileValid {B : Nat} (W : Nat) (p : Program) (hv : valid B p) (i : Nat) :
    ∀ R ∈ profiles W p i, ∀ ds ∈ R, Good B ds := by
  induction p generalizing i with
  | last f =>
    intro R hR ds hd
    simp [profiles] at hR
    subst R
    obtain rfl := List.mem_singleton.mp hd
    exact hv i
  | step f p ih =>
    intro R hR ds hd
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hR
    obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp hj
    rcases List.mem_cons.mp hd with h | h
    · subst ds; exact hv.1 i j
    · exact ih hv.2 j tail ht ds h

theorem run_iff (B W : Nat) (p : Program) (i x : Nat) :
    runs B W p i x ↔ ∃ R ∈ profiles W p i, x ∈ words B R := by
  induction p generalizing i x with
  | last f => simp [runs,profiles,words]
  | step f p ih =>
    constructor
    · rintro ⟨j,hj,d,hd,y,hy,rfl⟩
      obtain ⟨R,hR,hword⟩ := (ih j y).mp hy
      exact ⟨f i j :: R,
        List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,List.mem_map.mpr ⟨R,hR,rfl⟩⟩,
        List.mem_flatMap.mpr ⟨d,hd,List.mem_map.mpr ⟨y,hword,rfl⟩⟩⟩
    · rintro ⟨R,hR,hword⟩
      obtain ⟨j,hj,hm⟩ := List.mem_flatMap.mp hR
      obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp hm
      obtain ⟨d,hd,hm'⟩ := List.mem_flatMap.mp hword
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm'
      exact ⟨j,List.mem_range.mp hj,d,hd,y,(ih j y).mpr ⟨tail,ht,hy⟩,rfl⟩

theorem maxWitness {α : Type} (rs : List α) (f : α → Nat) (K : Nat)
    (h : ∀ R ∈ rs, f R ^ 2 ≤ K) : ∃ z, (∀ R ∈ rs, f R ≤ z) ∧ z^2 ≤ K := by
  induction rs with
  | nil => exact ⟨0,by simp,by simp⟩
  | cons a rs ih =>
    obtain ⟨z,hz,hk⟩ := ih (by intro R hR; exact h R (by simp [hR]))
    by_cases small : f a ≤ z
    · exact ⟨z,by simpa [small] using And.intro small hz,hk⟩
    · refine ⟨f a,?_,h a (by simp)⟩
      intro R hR
      rcases List.mem_cons.mp hR with rfl | hR
      · exact Nat.le_refl _
      · exact Nat.le_trans (hz R hR) (by omega)

/-- Every accepted set X, with no repeated listed inputs, obeys the finite
width–multiplicity inequality. W counts states per intermediate boundary.
The cap concerns the full accepting language, including all boundary profiles. -/
theorem widthBound {B W M : Nat} (pos : 0 < B)
    (p : Program) (good : valid B p) (start : Nat)
    (X : List Nat) (nd : X.Nodup) (hX : ∀ x ∈ X, runs B W p start x)
    (cap : Bounded (runs B W p start) M) :
    X.length ^ 2 ≤ (W ^ layers p)^2 * ((2*B-1)^M.log2*M) := by
  have make : Adapter B := fun ds ne good => ofDigits ds ne good.1 good.2
  let rs := profiles W p start
  let K := (2*B-1)^M.log2*M
  obtain ⟨z,hz,hk⟩ := maxWitness rs (fun R => (words B R).length) K (by
    intro R hR
    apply oneBound pos make R (profileValid W p good start R hR) _ cap
    intro x hx
    exact (run_iff B W p start x).mpr ⟨R,hR,hx⟩)
  have incl : X ⊆ rs.flatMap (words B) := by
    intro x hx
    exact List.mem_flatMap.mpr ((run_iff B W p start x).mp (hX x hx))
  have bound := Nat.le_trans (nd.length_le_of_subset incl) (flatBound rs (words B) z hz)
  have hc : rs.length = W^layers p := profileCount W p start
  rw [hc] at bound
  calc
    X.length ^ 2 ≤ ((W^layers p)*z)^2 := Nat.pow_le_pow_left bound 2
    _ = (W^layers p)^2 * z^2 := Nat.mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hk

#print axioms widthBound
end Erdos28.DigitProgram
