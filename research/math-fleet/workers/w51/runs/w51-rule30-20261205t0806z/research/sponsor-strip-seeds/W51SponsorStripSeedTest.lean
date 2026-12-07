import W51SponsorStripWidth

/-! An all-width test for the published Rule 30 right-strip tail criterion.
At the finite light-cone horizon, fixing the exterior input to false loses
no observed derivative. Thus one initial strip supplies a certificate
against a reference strip whenever every positive width rejects. -/
namespace W51.SponsorStripSeedTest

open Ruliology.CellularAutomata
open Rule30StripCertificates Rule30RunEnvelopes Rule30LongRunTails
open W51.SponsorStripWidth

/-- Advance a single right strip, fixing its remote exterior bit to white. -/
def evolve (K : Nat) : List Bool → Nat → Nat
  | [], x => x
  | a::v, x => evolve K v (stripStep K a false x)

/-- One masked output per tail input, sampled before the update. -/
def response (K : Nat) : List Bool → Nat → List Bool
  | [], _ => []
  | a::v, x => (a || x.testBit 0) :: response K v (stripStep K a false x)

private def Agrees (d x y : Nat) := ∀ i, i < d → x.testBit i = y.testBit i

/-- Every reference path is physically reachable. Conversely each physical
state agrees on the observed prefix with some reference path. -/
private structure Model (d K A : Nat) (f : Nat → Nat) : Prop where
  member : ∀ s, s < 2^K → f s < 2^K ∧ A.testBit (f s) = true
  cover : ∀ y, y < 2^K → A.testBit y = true →
    ∃ s, s < 2^K ∧ Agrees d y (f s)

private theorem full_model (d K : Nat) : Model d K (fullSet K) id := by
  constructor
  · intro s hs
    refine ⟨hs,?_⟩
    simp only [id_eq, fullSet, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hs
  · intro y hy _
    exact ⟨y,hy,fun _ _ => rfl⟩

private theorem next_agrees {d K x y : Nat} (a z : Bool)
    (hx : x < 2^K) (hy : y < 2^K) (room : d+1 ≤ K) (equal : Agrees (d+1) x y) :
    Agrees d (stripStep K a z x) (stripStep K a false y) := by
  intro i hi
  rw [testBit_stripStep K a z x hx i (by omega),
    testBit_stripStep K a false y hy i (by omega)]
  simp only [ite_eq_right (show i+1 ≠ K by omega)]
  rw [equal (i-1) (by omega), equal i (by omega), equal (i+1) (by omega)]

private theorem next_model {d K A : Nat} {f : Nat → Nat}
    (a : Bool) (room : d+1 ≤ K) (m : Model (d+1) K A f) :
    Model d K (image K a A) (fun s => stripStep K a false (f s)) := by
  constructor
  · intro s hs
    obtain ⟨bound,present⟩ := m.member s hs
    exact ⟨stripStep_lt _ _ _ _, mem_imageAux present false (2^K) bound⟩
  · intro y _ hit
    refine imageAux_forall K a A (fun t =>
      ∃ s, s < 2^K ∧ Agrees d t (stripStep K a false (f s))) ?_ (2^K) (by omega) y hit
    intro x hx present z
    obtain ⟨s,hs,eq⟩ := m.cover x hx present
    exact ⟨s,hs,next_agrees a z hx (m.member s hs).1 room eq⟩

private theorem word_model (v : List Bool) {d K A : Nat} {f : Nat → Nat}
    (room : v.length+d ≤ K) (m : Model (v.length+d) K A f) :
    Model d K (applyWord K v A) (fun s => evolve K v (f s)) := by
  induction v generalizing A f with
  | nil => simpa only [List.length_nil, Nat.zero_add] using m
  | cons a v ih =>
    have size : (a::v).length+d = (v.length+d)+1 := by
      simp only [List.length_cons]
      omega
    rw [size] at m room
    exact ih (by omega) (next_model a room m)

private theorem gate_iff {d K A : Nat} {f : Nat → Nat}
    (a : Bool) (m : Model (d+1) K A f) :
    (a || colConst K A false || colConst K A true) = true ↔
    ∀ s, s < 2^K → (a || (f s).testBit 0) = (a || (f 0).testBit 0) := by
  cases a with
  | true => simp
  | false =>
    simp only [Bool.false_or, Bool.or_eq_true]
    constructor
    · intro gate s hs
      obtain ⟨hy,hit⟩ := m.member s hs
      obtain ⟨hz,zero⟩ := m.member 0 (Nat.two_pow_pos K)
      rcases gate with lo|hi
      · exact (colConst_testBit lo hy hit).trans (colConst_testBit lo hz zero).symm
      · exact (colConst_testBit hi hy hit).trans (colConst_testBit hi hz zero).symm
    · intro same
      have agree : colConst K A ((f 0).testBit 0) = true := by
        apply colConst_of_forall
        intro y hy here
        obtain ⟨s,hs,eq⟩ := m.cover y hy here
        exact (eq 0 (by omega)).trans (same s hs)
      cases bit : (f 0).testBit 0 with
      | false => exact Or.inl (bit ▸ agree)
      | true => exact Or.inr (bit ▸ agree)

private theorem response_iff (w : List Bool) {K A : Nat} {f : Nat → Nat}
    (room : w.length ≤ K) (m : Model w.length K A f) :
    tailOK K A w = true ↔ ∀ s, s < 2^K → response K w (f s) = response K w (f 0) := by
  induction w generalizing A f with
  | nil => simp [tailOK,response]
  | cons a w ih =>
    rw [tailOK, Bool.and_eq_true]
    have more := ih (A := image K a A) (f := fun s => stripStep K a false (f s))
      (Nat.le_trans (Nat.le_succ w.length) room)
      (next_model a room m)
    constructor
    · rintro ⟨gate,tail⟩ s hs
      change (a || (f s).testBit 0) :: _ = (a || (f 0).testBit 0) :: _
      rw [(gate_iff a m).mp gate s hs, more.mp tail s hs]
    · intro all
      exact ⟨(gate_iff a m).mpr (fun s hs => (List.cons.inj (all s hs)).1),
        more.mpr (fun s hs => (List.cons.inj (all s hs)).2)⟩

/-- The warmup may be any input word. Its length and the observed tail length
together determine how much of the initial strip can affect a sampled bit. -/
theorem word_horizon_iff (K : Nat) (v w : List Bool) (room : v.length+w.length ≤ K) :
    tailOK K (applyWord K v (fullSet K)) w = true ↔ ∀ s, s < 2^K →
      response K w (evolve K v s) = response K w (evolve K v 0) :=
  response_iff w (by omega) (word_model v room (full_model _ K))

/-- Above the horizon, universal agreement of deterministic masked output words
is equivalent to the published checker with independent exterior bits. -/
theorem horizon_iff (K r : Nat) (w : List Bool) (room : r+w.length ≤ K) :
    tailOK K (longSet K r) w = true ↔ ∀ s, s < 2^K →
      response K w (evolve K (List.replicate r true) s) =
      response K w (evolve K (List.replicate r true) 0) := by
  exact word_horizon_iff K (List.replicate r true) w (by simpa using room)

/-- A Boolean test of all positive widths using only independent single-strip
trajectories at one finite width and a fixed reference trajectory. -/
def seedTest (r : Nat) (w : List Bool) : Bool :=
  let K := max 1 (r+w.length)
  let output := fun s => response K w (evolve K (List.replicate r true) s)
  (List.range (2^K)).all fun s => output s == output 0

theorem some_width_iff_seedTest (r : Nat) (w : List Bool) :
    (∃ K, 0 < K ∧ tailOK K (longSet K r) w = true) ↔ seedTest r w = true := by
  rw [some_width_iff, horizon_iff _ _ _ (Nat.le_max_right _ _)]
  simp only [seedTest, List.all_eq_true, List.mem_range, beq_iff_eq]

/-- A single initial strip distinct in masked output from the zero reference
is necessary and sufficient for simultaneous failure at every positive width. -/
theorem all_width_obstruction (r : Nat) (w : List Bool) :
    (∀ K, 0 < K → tailOK K (longSet K r) w ≠ true) ↔
    ∃ s, s < 2^(max 1 (r+w.length)) ∧
      let K := max 1 (r+w.length)
      response K w (evolve K (List.replicate r true) s) ≠
        response K w (evolve K (List.replicate r true) 0) := by
  classical
  have eq := (some_width_iff r w).trans (horizon_iff _ _ _ (Nat.le_max_right _ _))
  constructor
  · intro none
    apply Classical.byContradiction
    intro noWitness
    have all : ∀ s, s < 2^(max 1 (r+w.length)) →
        response (max 1 (r+w.length)) w (evolve (max 1 (r+w.length)) (List.replicate r true) s) =
        response (max 1 (r+w.length)) w (evolve (max 1 (r+w.length)) (List.replicate r true) 0) := by
      intro s hs
      apply Classical.byContradiction
      intro distinct
      exact noWitness ⟨s,hs,distinct⟩
    obtain ⟨K,hK,yes⟩ := eq.mpr all
    exact none K hK yes
  · rintro ⟨s,hs,distinct⟩ K hK yes
    exact distinct (eq.mp ⟨K,hK,yes⟩ s hs)

#print axioms word_horizon_iff
#print axioms horizon_iff
#print axioms some_width_iff_seedTest
#print axioms all_width_obstruction
end W51.SponsorStripSeedTest
