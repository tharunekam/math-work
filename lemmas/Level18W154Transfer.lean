prelude
import Extended53RouteSeedBridge

/-! Transfer the original two W154 path lemmas to the entire ordered 263-row table. -/
namespace Level18W154Transfer
open Level18RouteCriterion

abbrev PathTest := List Nat → Nat → Nat → List Nat → Bool

/-- Equations of W154's path recognizer. Both are definitional for its public source. -/
structure PathEquations (F : PathTest) : Prop where
  nil (good : List Nat) (p finish : Nat) : F good p finish [] = decide (p = finish)
  cons (good : List Nat) (p finish s : Nat) (rest : List Nat) :
    F good p finish (s::rest) = (decide (s ∈ good ∧ s ∣ p+1) && F good s finish rest)

private theorem accepted {F : PathTest} (eqs : PathEquations F) (good xs : List Nat) (p : Nat)
    (inside : ∀ s ∈ xs, s ∈ good) (steps : follows p xs = true) :
    F good p (endpoint p xs) xs = true := by
  induction xs generalizing p with
  | nil => rw [eqs.nil]; exact decide_eq_true rfl
  | cons s ss ih =>
    obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.mp steps
    rw [eqs.cons]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨inside _ (.head _), of_decide_eq_true one⟩,
      ih s (fun x hx => inside x (.tail _ hx)) rest⟩

/-- These hypotheses are the specialized conclusions of W154's square_path and meeting_paths. -/
structure Implications (F : PathTest) (E : Nat → Prop) (e : Nat) : Prop where
  square {good : List Nat} (ordinary : ∀ p ∈ good, E p) {m q p r : Nat} (xs : List Nat) :
    q ∈ good → r ∈ good → F good q p xs = true → r^2 ∣ p+1 → q ∣ 53^m+1 →
      e % (2*m) ≠ m
  meeting {good : List Nat} (ordinary : ∀ p ∈ good, E p) {m q p s r : Nat} (xs ys : List Nat) :
    q ∈ good → r ∈ good → F good q p xs = true → F good q s ys = true →
      p ≠ s → r ∣ p+1 → r ∣ s+1 → q ∣ 53^m+1 → e % (2*m) ≠ m

/-- The two path implications exclude every published cofactor using its canonical modular seed. -/
theorem exclusions {F : PathTest} {E : Nat → Prop} {e : Nat} (eqs : PathEquations F)
    (laws : Implications F E e) (domain : ∀ w ∈ Extended53Routes.rows, ∀ p ∈ localVertices w, E p)
    {d q : Nat} (entry : (d,q) ∈ ExtendedSeed53.seeds) : e % (2*(262144*d)) ≠ 262144*d := by
  rw [← Extended53RouteSeedBridge.seed_table] at entry
  obtain ⟨w,mem,pair⟩ := List.mem_map.mp entry
  cases pair
  obtain ⟨validLeft, obs⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp Extended53Routes.certified w mem)
  have left (p : Nat) (hp : p ∈ w.left) : p ∈ localVertices w :=
    .tail _ (.tail _ (List.mem_append_left _ hp))
  have rt := accepted eqs (localVertices w) w.left w.seed left validLeft
  have root := Extended53RouteSeedBridge.component mem
  have seed : w.seed ∈ localVertices w := .head _
  have common : w.common ∈ localVertices w := .tail _ (.head _)
  cases shape : w.right with
  | none =>
    rw [shape] at obs
    exact laws.square (domain w mem) w.left seed common rt (of_decide_eq_true obs) root
  | some ys =>
    rw [shape] at obs
    obtain ⟨validRight, obs⟩ := Bool.and_eq_true_iff.mp obs
    obtain ⟨ne,d1,d2⟩ := of_decide_eq_true obs
    have right (p : Nat) (hp : p ∈ ys) : p ∈ localVertices w := by
      apply List.Mem.tail
      apply List.Mem.tail
      apply List.mem_append_right
      simpa only [shape, Option.getD_some] using hp
    exact laws.meeting (domain w mem) w.left ys seed common rt (accepted eqs _ ys w.seed right validRight)
      ne d1 d2 root

end Level18W154Transfer
