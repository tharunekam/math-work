import ClassifierTwinsFinite

namespace Cage70.Twins

theorem sum_six (f : I → ℕ) :
    ∑ i, f i = (f 0 + f 1) + (f 2 + f 3) + (f 4 + f 5) := by
  simp [I, Fin.sum_univ_succ, add_assoc]

namespace Orbit

def ab (M : Mat) : Tile := (enc (M 0), enc (M 1))
def cd (M : Mat) : Tile := (enc (M 2), enc (M 3))
def ef (M : Mat) : Tile := (enc (M 4), enc (M 5))

private theorem recover (M : Mat) : mat (ab M) (cd M) (ef M) = M := by
  funext i j
  fin_cases i <;> exact decode _ _

private theorem zeroClear {w : ℕ} (h : ∀ i : I, w.testBit i.val = false) : clear w = true := by
  have a : w.testBit 0 = false := h 0
  have b : w.testBit 1 = false := h 1
  have c : w.testBit 2 = false := h 2
  have d : w.testBit 3 = false := h 3
  have e : w.testBit 4 = false := h 4
  have f : w.testBit 5 = false := h 5
  simp [clear,a,b,c,d,e,f]

private theorem inPairs {M : Mat} {n : ℕ} (h : Laws n M) {i j : I}
    (ne : i ≠ j) (eq : i.val / 2 = j.val / 2)
    {xs ys : List ℕ} {s : Bool} (hi : enc (M i) ∈ xs) (hj : enc (M j) ∈ ys)
    (ord : s = true → enc (M i) ≤ enc (M j)) :
    (enc (M i), enc (M j)) ∈ pairs xs ys s := by
  apply List.mem_flatMap.mpr
  refine ⟨_,hi,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨hj, ?_⟩, rfl⟩⟩
  rw [Bool.and_eq_true]
  refine ⟨?_,zeroClear ?_⟩
  · cases s with
    | false => rfl
    | true => exact decide_eq_true (ord rfl)
  · intro k
    rw [Nat.testBit_and, decode, decode]
    cases he : M i k with
    | false => rfl
    | true => rw [h.cs _ _ _ ne eq he]; rfl

private theorem firstIn {M : Mat} {n : ℕ} (h : Laws n M) : ab M ∈ first n := by
  refine inPairs h (i := 0) (j := 1) (by decide) (by decide) ?_ ?_ (by simp)
  · by_cases e : n = 10
    · have z : M 0 = fun _ => false := funext (h.path e).1
      simp [firstList, e, z, enc]
    · simp only [firstList, if_neg e]
      by_cases u : n = 11
      · rw [if_pos u]
        exact (weights h 0).2.1 (by simp [h.full e,u])
      · rw [if_neg u]
        exact (weights h 0).2.2.1 (by simp [h.full e,u])
  · by_cases e : n = 10
    · rw [secondList, if_pos e]
      exact (weights h 1).2.2.2.2 ((h.path e).2.1 1) (h.path e).2.2.1
    · rw [secondList, if_neg e]
      exact (weights h 1).2.2.1 (by simp [h.full e])

private theorem later {M : Mat} {n : ℕ} (h : Laws n M) {i : I}
    (e0 : i ≠ 0) : enc (M i) ∈ restList n := by
  by_cases e : n = 10
  · rw [restList, if_pos e]
    exact (weights h i).2.2.2.1 ((h.path e).2.1 i)
  · rw [restList, if_neg e]
    exact (weights h i).2.2.1 (by simp [h.full e,e0])

private theorem capacity : ∀ a b c d e f : Bool,
    let count := ((if a then 1 else 0) + (if b then 1 else 0)) +
      ((if c then 1 else 0) + (if d then 1 else 0)) +
      ((if e then 1 else 0) + (if f then 1 else 0))
    let x := a || b
    let y := c || d
    let z := e || f
    (count ≤ 2 → (x && y && z) = false) ∧
    (count ≤ 1 → ((x && y) || (x && z) || (y && z)) = false) := by
  decide +kernel

private theorem fits {M : Mat} {n : ℕ} (h : Laws n M) (ord : Ordered M) :
    allowedTriple n (ab M) (cd M) (ef M) = true := by
  have small (j : I) := capacity (M 0 j) (M 1 j) (M 2 j) (M 3 j) (M 4 j) (M 5 j)
  unfold allowedTriple
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨decide_eq_true ord.2.2, zeroClear ?_⟩, ?_⟩, ?_⟩
  · intro j
    simp only [used, ab, cd, ef, Nat.testBit_and, Nat.testBit_or, decode]
    apply (small j).1
    simpa only [degree_sum, sum_six] using h.col j
  · by_cases e : n = 11
    · have z : ((used (ab M) &&& used (cd M)) ||| (used (ab M) &&& used (ef M)) |||
         (used (cd M) &&& used (ef M))).testBit (0 : I).val = false := by
        simp only [used, ab, cd, ef, Nat.testBit_and, Nat.testBit_or, decode]
        apply (small 0).2
        simpa only [degree_sum, sum_six] using h.deficit e
      rw [Bool.or_eq_true]
      right
      have neg {x : Bool} (hx : x = false) : (!x) = true := by simp [hx]
      exact neg z
    · simp [e]
  · by_cases e : n = 10
    · rw [Bool.or_eq_true]
      right
      apply decide_eq_true
      have wt (i : I) := (weights h i).1
      simp only [val, ab, cd, ef, wt]
      simpa only [sum_six] using (h.path e).2.2.2
    · simp [e]

theorem candidate {M : Mat} {n : ℕ} (h : Laws n M) (ord : Ordered M) :
    (cd M, ef M) ∈ candidates n (ab M) := by
  have b : cd M ∈ rest n :=
    inPairs h (i := 2) (j := 3) (by decide) (by decide)
      (later h (by decide)) (later h (by decide)) (fun _ => ord.1)
  have c : ef M ∈ rest n :=
    inPairs h (i := 4) (j := 5) (by decide) (by decide)
      (later h (by decide)) (later h (by decide)) (fun _ => ord.2.1)
  exact List.mem_flatMap.mpr ⟨_,b,List.mem_map.mpr
    ⟨_, List.mem_filter.mpr ⟨c,fits h ord⟩,rfl⟩⟩

theorem initial {M : Mat} {n : ℕ} (h : Laws n M) :
    ∃ q : Equiv.Perm I, Allowed (n != 12) q ∧
      ab (fun i j => M i (q j)) ∈ (pages n).map Prod.fst := by
  have ok : firstOK n = true := by
    have c := initials
    simp only [Bool.and_eq_true] at c
    rcases h.kind with e | e | e
    · rw [e]; exact c.1.1
    · rw [e]; exact c.1.2
    · rw [e]; exact c.2
  obtain ⟨q,_,hq⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok _ (firstIn h))
  unfold hit at hq
  have hh := of_decide_eq_true hq
  have w : n ≠ 12 → q.val < 8 := hh.1
  refine ⟨perm q, permitted (fun e => w (by simpa using e)), ?_⟩
  have m : move (ab M) q ∈ (pages n).map Prod.fst := hh.2
  simp only [move, ab, rotate, decode] at m
  exact m

private theorem witness {n : ℕ} {a b c : Tile} {ts : List (Tile × Tile)}
    (mem : (b,c) ∈ ts) {w : ℕ} (ok : check n a ts w = true) :
    ∃ v, inspect n (mat a b c) v = true := by
  induction ts generalizing w with
  | nil => simp at mem
  | cons t ts ih =>
    obtain ⟨d,e⟩ := t
    simp only [check, Bool.and_eq_true] at ok
    rcases List.mem_cons.mp mem with eq | mem
    · cases eq
      exact ⟨_,ok.1⟩
    · exact ih mem ok.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem packed {M : Mat} {n : ℕ} (h : Laws n M) (ord : Ordered M)
    (m : ab M ∈ (pages n).map Prod.fst) : ∃ w, inspect n M w = true := by
  have ok : pagesOK n = true := by
    rcases h.kind with e | e | e
    · rw [e]; exact all12
    · rw [e]; exact all11
    · rw [e]; exact all10
  obtain ⟨⟨a,w⟩,ha,he⟩ := List.mem_map.mp m
  change a = ab M at he
  subst a
  have checked : check n (ab M) (candidates n (ab M)) w = true :=
    List.all_eq_true.mp ok (ab M,w) ha
  obtain ⟨v,hv⟩ := witness (a := ab M) (w := w) (candidate h ord) checked
  rw [recover] at hv
  exact ⟨v,hv⟩

end Orbit

open Orbit

set_option maxHeartbeats 0 in
theorem classify {n : ℕ} {M : Mat} (h : Laws n M) :
    ∃ (k : Fin 174) (p q : Equiv.Perm I) (t : Bool),
    kind k = n ∧ Allowed (n != 12) p ∧ Allowed (n != 12) q ∧
      ∀ i j, (if t then M (p j) (q i) else M (p i) (q j)) = mask (seed k) i j := by
  obtain ⟨v,hv,ha⟩ := initial h
  obtain ⟨u,hu,ord⟩ := orderRows (fun i j => M i (v j))
  have hu' : Allowed (n != 12) u := hu.weaken (fun _ => rfl)
  have hb : ab (changeLabels M u v) ∈ (pages n).map Prod.fst := by
    unfold ab changeLabels
    rw [(hu.2 rfl).1, (hu.2 rfl).2]
    exact ha
  obtain ⟨w,hw⟩ := packed (h.relabel hu' hv) ord hb
  unfold inspect at hw
  obtain ⟨hk, hpq, eq⟩ := of_decide_eq_true hw
  have hp : Allowed (n != 12) (perm (px w)) :=
    permitted (fun e => (hpq (by simpa using e)).1)
  have hq : Allowed (n != 12) (perm (py w)) :=
    permitted (fun e => (hpq (by simpa using e)).2)
  exact ⟨rep w, (perm (px w)).trans u, (perm (py w)).trans v,
    w.testBit 20, hk, hp.trans hu', hq.trans hv, eq⟩

end Cage70.Twins

#print axioms Cage70.Twins.Orbit.initial
#print axioms Cage70.Twins.Orbit.candidate
#print axioms Cage70.Twins.Orbit.packed
#print axioms Cage70.Twins.classify
