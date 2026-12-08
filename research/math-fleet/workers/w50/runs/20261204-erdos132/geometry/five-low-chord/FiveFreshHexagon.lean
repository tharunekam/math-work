import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Erdos132.FiveFreshHexagon

abbrev Site := ℤ × ℤ
def pins : List Site := [(3,3),(-3,3),(-6,0),(-3,-3),(3,-3)]
def extra : List Site := [(0,0),(6,0),(0,-4),(-9,1),(-6,-2),(-3,1),(3,-1),(3,1),
  (0,2),(0,4),(6,2),(6,-2),(-3,-1),(-6,2),(0,-2),(-9,-1)]
def palette : List ℤ := [12,36,48,84,108,144,156,192]
def distSq (p q : Site) : ℤ := (p.1-q.1)^2+3*(p.2-q.2)^2
def scale36 (p : Site) : Site := (36*p.1,36*p.2)
def reconstruct (a b c : ℤ) : Site := (3*(b-a),2*(c-a)-3*(b-a))

/-- For the first three marked vertices, the proposed integer reconstruction
agrees with the real coordinates multiplied by exactly 36. -/
theorem real_reconstruction {x y a b c : ℝ}
    (ha : (x-3)^2+3*(y-3)^2=a)
    (hb : (x+3)^2+3*(y-3)^2=b)
    (hc : (x+6)^2+3*y^2=c) :
    36*x=3*(b-a) ∧ 36*y=2*(c-a)-3*(b-a) := by
  constructor
  · linear_combination 3*hb-3*ha
  · linear_combination 2*hc-3*hb+ha

def allowed (p : Site) : Bool :=
  pins.all fun q => (palette.map (fun l => 36^2*l)).contains (distSq p (scale36 q))

def candidatesCovered : Bool := palette.all fun a => palette.all fun b => palette.all fun c =>
  let p := reconstruct a b c
  !allowed p || (extra.map scale36).contains p

def distances : List Site → List ℤ
  | [] => []
  | x::xs => (xs.map (distSq x)) ++ distances xs

def goodLarge (xs : List Site) : Bool := Id.run do
  let board := pins ++ xs
  let ds := distances board
  if !ds.all (fun h => palette.contains h) then return true
  let m := palette.map fun h => ds.count h
  return m.all (fun k => 0 < k) &&
    4 ≤ (m.filter (fun k => k ≤ board.length)).length &&
    2 ≤ (m.filter (fun k => k ≤ 9)).length && board.length ≤ 19

/-- Omitting at most four of the sixteen candidates covers all orders ≥17. -/
def largeSubsets : List Site → Nat → List Site → Bool
  | [], _, chosen => goodLarge chosen
  | p::ps, 0, chosen => goodLarge (chosen ++ (p::ps))
  | p::ps, n+1, chosen =>
      largeSubsets ps (n+1) (p::chosen) && largeSubsets ps n chosen

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem exact_candidate_cover : candidatesCovered = true := by decide +kernel

private theorem distance_mem {p q : Site} (hne : p ≠ q) (xs : List Site)
    (hp : p ∈ xs) (hq : q ∈ xs) : distSq p q ∈ distances xs := by
  induction xs with
  | nil => simp at hp
  | cons a tail ih =>
    simp only [List.mem_cons] at hp hq
    simp only [distances, List.mem_append, List.mem_map]
    rcases hp with h | h
    · subst a
      rcases hq with hq | hq
      · exact (hne hq.symm).elim
      · exact Or.inl ⟨q,hq,rfl⟩
    · rcases hq with hq | hq
      · subst a
        left
        refine ⟨p,h,?_⟩
        unfold distSq
        ring
      · exact Or.inr (ih h hq)

private theorem good_of_forbidden {p q : Site} (hne : p ≠ q) (bad : distSq p q ∉ palette)
    {xs : List Site} (hp : p ∈ xs) (hq : q ∈ xs) : goodLarge xs = true := by
  have hmem := distance_mem hne (pins ++ xs) (List.mem_append_right _ hp) (List.mem_append_right _ hq)
  have witness : ∃ h ∈ distances (pins ++ xs), h ∉ palette := ⟨_, hmem, bad⟩
  simp [goodLarge, witness]

theorem large_of_forbidden {p q : Site} (hne : p ≠ q) (bad : distSq p q ∉ palette)
    (rest : List Site) (budget : Nat) (xs : List Site) (hp : p ∈ xs) (hq : q ∈ xs) :
    largeSubsets rest budget xs = true := by
  induction rest generalizing budget xs with
  | nil => exact good_of_forbidden hne bad hp hq
  | cons a tail ih =>
    cases budget with
    | zero =>
      exact good_of_forbidden hne bad (List.mem_append_left _ hp) (List.mem_append_left _ hq)
    | succ n =>
      exact Bool.and_eq_true_iff.mpr
        ⟨ih (n+1) (a::xs) (List.mem_cons_of_mem _ hp) (List.mem_cons_of_mem _ hq),
          ih n xs hp hq⟩
def forbidden : List (Site × Site) := [
  ((-9,1),(6,0)), ((-9,1),(6,2)), ((-9,1),(6,-2)),
  ((-9,-1),(6,0)), ((-9,-1),(6,2)), ((-9,-1),(6,-2))]

def containsForbidden (xs : List Site) : Bool :=
  forbidden.any fun e => xs.contains e.1 && xs.contains e.2

private theorem forbidden_correct : forbidden.all
    (fun e => decide (e.1 ≠ e.2 ∧ distSq e.1 e.2 ∉ palette)) = true := by decide +kernel

theorem reject_forbidden (xs : List Site) (h : containsForbidden xs = true) :
    ∃ p ∈ xs, ∃ q ∈ xs, p ≠ q ∧ distSq p q ∉ palette := by
  obtain ⟨e, he, hxy⟩ := List.any_eq_true.mp h
  obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp hxy
  exact ⟨e.1, List.contains_iff_mem.mp hx, e.2, List.contains_iff_mem.mp hy,
    of_decide_eq_true (List.all_eq_true.mp forbidden_correct e he)⟩

def fastLarge : List Site → Nat → List Site → Bool
  | [], _, xs => containsForbidden xs || goodLarge xs
  | a::tail, 0, xs => containsForbidden (xs ++ a::tail) || goodLarge (xs ++ a::tail)
  | a::tail, n+1, xs => containsForbidden xs ||
    (fastLarge tail (n+1) (a::xs) && fastLarge tail n xs)

theorem fast_sound (rest : List Site) (n : Nat) (xs : List Site)
    (h : fastLarge rest n xs = true) : largeSubsets rest n xs = true := by
  induction rest generalizing n xs with
  | nil =>
    rcases Bool.or_eq_true_iff.mp h with H | H
    · obtain ⟨p,hp,q,hq,hn,hb⟩ := reject_forbidden xs H
      exact large_of_forbidden hn hb [] n xs hp hq
    · exact H
  | cons a tail ih =>
    cases n with
    | zero =>
      rcases Bool.or_eq_true_iff.mp h with H | H
      · obtain ⟨p,hp,q,hq,hn,hb⟩ := reject_forbidden _ H
        exact large_of_forbidden hn hb [] 0 _ hp hq
      · exact H
    | succ n =>
      rcases Bool.or_eq_true_iff.mp h with H | H
      · obtain ⟨p,hp,q,hq,hn,hb⟩ := reject_forbidden xs H
        exact large_of_forbidden hn hb (a::tail) (n+1) xs hp hq
      · obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp H
        exact Bool.and_eq_true_iff.mpr ⟨ih _ _ h₁,ih _ _ h₂⟩
theorem optimized_population : fastLarge extra 4 [] = true := by decide +kernel
theorem global_pair_multiplicities : largeSubsets extra 4 [] = true :=
  fast_sound extra 4 [] optimized_population

#print axioms real_reconstruction
#print axioms exact_candidate_cover
#print axioms global_pair_multiplicities
end Erdos132.FiveFreshHexagon
