import Rule30ArrivalSign

/-!
Adaptive observation of a nineteen-tick first-arrival trace. The finite edge
periods used here are those in the earlier mirror-separation construction
of Troy Lowry and OpenAI Codex, R30-20261024-ad6cac.
-/
namespace W51.AdaptiveSign
open W51.ArrivalSign

/-- A reading branches first on white and then on black. -/
inductive Plan where
  | stop (west : Bool)
  | read (age : ℕ) (white black : Plan)

namespace Plan
def answer : Plan → (ℕ → Bool) → Bool
  | .stop b, _ => b
  | .read r a b, f => if f r then b.answer f else a.answer f

def path : Plan → (ℕ → Bool) → List ℕ
  | .stop _, _ => []
  | .read r a b, f => r :: (if f r then b.path f else a.path f)

def depth : Plan → ℕ
  | .stop _ => 0
  | .read _ a b => max a.depth b.depth + 1

def bounded : Plan → Prop
  | .stop _ => True
  | .read r a b => r < 19 ∧ a.bounded ∧ b.bounded

def fromAge : ℕ → Plan → Prop
  | _, .stop _ => True
  | n, .read r a b => n ≤ r ∧ fromAge (r+1) a ∧ fromAge (r+1) b

theorem agrees (p : Plan) (f g : ℕ → Bool) (h : ∀ r ∈ p.path f, f r = g r) :
    p.answer f = p.answer g := by
  induction p with
  | stop _ => rfl
  | read r a b ia ib =>
    have same : f r = g r := h r (by simp [path])
    cases c : f r
    · have cg : g r = false := same.symm.trans c
      simp only [answer,c,cg,Bool.false_eq_true,if_false]
      apply ia
      intro j hj
      exact h j (List.mem_cons_of_mem r (by simpa only [c,Bool.false_eq_true,if_false] using hj))
    · have cg : g r = true := same.symm.trans c
      simp only [answer,c,cg,if_true]
      apply ib
      intro j hj
      exact h j (List.mem_cons_of_mem r (by simpa only [c,if_true] using hj))

theorem length_le (p : Plan) (f : ℕ → Bool) : (p.path f).length ≤ p.depth := by
  induction p with
  | stop _ => exact Nat.le_refl _
  | read r a b ia ib =>
    have la := Nat.le_max_left a.depth b.depth
    have lb := Nat.le_max_right a.depth b.depth
    cases c : f r <;> simp [path,depth,c] <;> omega

theorem in_window (p : Plan) (h : p.bounded) (f : ℕ → Bool) (r : ℕ)
    (hr : r ∈ p.path f) : r < 19 := by
  induction p with
  | stop _ => simp [path] at hr
  | read t a b ia ib =>
    rcases List.mem_cons.mp hr with e | mem
    · simpa only [e] using h.1
    · cases c : f t
      · exact ia h.2.1 (by simpa only [c,Bool.false_eq_true,if_false] using mem)
      · exact ib h.2.2 (by simpa only [c,if_true] using mem)

theorem path_ge (p : Plan) (n : ℕ) (h : p.fromAge n) (f : ℕ → Bool)
    (r : ℕ) (hr : r ∈ p.path f) : n ≤ r := by
  induction p generalizing n with
  | stop _ => simp [path] at hr
  | read t a b ia ib =>
    rcases List.mem_cons.mp hr with e | mem
    · simpa only [e] using h.1
    · cases c : f t
      · have later := ia (t+1) h.2.1 (by simpa only [c,Bool.false_eq_true,if_false] using mem)
        exact h.1.trans (by omega)
      · have later := ib (t+1) h.2.2 (by simpa only [c,if_true] using mem)
        exact h.1.trans (by omega)
end Plan

def west (d r : ℕ) : Bool := Rule30.state (d+r) (-(d : ℤ))
def east (d r : ℕ) : Bool := Rule30.state (d+r) (d : ℤ)
def Correct (p : Plan) : Prop :=
  (∀ d : ℕ, 0 < d → p.answer (west d) = true) ∧ (∀ d : ℕ, p.answer (east d) = false)

private abbrev E := Plan.stop false
private abbrev W := Plan.stop true
private abbrev q := Plan.read

def anyOrder : Plan :=
  q 16 (q 1 E (q 3 (q 4 E (q 5 W E)) E))
    (q 12 (q 14 (q 18 E (q 7 W E)) E) (q 3 (q 5 (q 1 E W) E) (q 9 E (q 11 W E))))

def chronological : Plan :=
  q 3 (q 8 (q 9 E (q 10 (q 13 E (q 14 E W)) E)) (q 9 E (q 10 E (q 11 (q 12 E W) E))))
      (q 8 (q 9 E (q 11 (q 12 E W) E)) (q 9 E (q 11 (q 16 E (q 18 E W)) E)))

private abbrev l := ArrivalSign.leftRead
private abbrev e := ArrivalSign.rightRead
private theorem l_phys (d r : ℕ) (hr : r < 19) : l d r = west d r :=
  ArrivalSign.left_physical d r hr
private theorem e_phys (d r : ℕ) (hr : r < 19) : e d r = east d r :=
  ArrivalSign.right_physical d r hr

private theorem reduceLeft (p : Plan) (hp : p.bounded) (d : ℕ) (hd : 0 < d)
    (table : ∀ i : Fin 24, 0 < i.val → p.answer (l i.val) = true) :
    p.answer (west d) = true := by
  have physical := p.agrees (west d) (l d) (fun r hr => (l_phys d r (p.in_window hp _ _ hr)).symm)
  rw [physical]
  by_cases small : d < 24
  · exact table ⟨d,small⟩ hd
  · let b := 20+d%4
    have same (r : ℕ) : l d r = l b r := by
      have times : d+r = (b+r)+((d-20)/4)*4 := by dsimp [b]; omega
      unfold l ArrivalSign.leftRead
      rw [times, FirstDiscrepancy.repeat_blocks (b+r) ((d-20)/4) (by dsimp [b]; omega)]
    exact (p.agrees _ _ fun r _ => same r).trans
      (table ⟨b, by dsimp [b]; omega⟩ (by dsimp [b]; omega))

private theorem reduceRight (p : Plan) (hp : p.bounded) (d : ℕ)
    (table : ∀ i : Fin 256, p.answer (e i.val) = false) :
    p.answer (east d) = false := by
  have blocks (t m : ℕ) : MirrorFirst.front (t+m*256) = MirrorFirst.front t := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, MirrorFirst.front_period, ih]
  have same (r : ℕ) (hr : r < 19) : east d r = e (d%256) r := by
    rw [← e_phys _ _ hr]
    unfold e ArrivalSign.rightRead
    rw [show d+r = (d%256+r)+(d/256)*256 by omega, blocks]
  exact (p.agrees _ _ fun r hr => same r (p.in_window hp _ _ hr)).trans (table ⟨d%256, by omega⟩)

private theorem certify (p : Plan) (hp : p.bounded)
    (left : ∀ i : Fin 24, 0 < i.val → p.answer (l i.val) = true)
    (right : ∀ i : Fin 256, p.answer (e i.val) = false) : Correct p :=
  ⟨fun d hd => reduceLeft p hp d hd left, fun d => reduceRight p hp d right⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem query_bounds :
    anyOrder.bounded ∧ chronological.bounded ∧ chronological.fromAge 0 := by
  dsimp only [anyOrder, chronological, q, E, W, Plan.bounded, Plan.fromAge]
  repeat' apply And.intro
  all_goals decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem five_suffice : Correct anyOrder ∧ anyOrder.bounded ∧ anyOrder.depth = 5 := by
  exact ⟨certify anyOrder query_bounds.1 (by decide +kernel) (by decide +kernel), query_bounds.1, by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem six_chronological : Correct chronological ∧ chronological.bounded ∧ chronological.fromAge 0 ∧
    chronological.depth = 6 := by
  exact ⟨certify chronological query_bounds.2.1 (by decide +kernel) (by decide +kernel),
    query_bounds.2.1, query_bounds.2.2, by decide⟩

private def keys : List ℕ := [7,12,14,16,18]

private def witnesses : List (ℕ × List ℕ) := [
  ⟨256, [18]⟩,
  ⟨128, [16, 17]⟩,
  ⟨46, [3, 8, 12]⟩,
  ⟨62, [3, 7, 14]⟩,
  ⟨60, [4, 5, 11, 12]⟩,
  ⟨26, [3, 4, 8, 13, 16]⟩,
  ⟨168, [6, 10, 11, 12, 15]⟩,
  ⟨184, [6, 7, 8, 9, 13]⟩,
  ⟨2, [3, 4, 6, 9, 10, 14]⟩,
  ⟨112, [7, 8, 9, 10, 11, 12]⟩,
  ⟨156, [4, 5, 9, 10, 12, 13, 14]⟩,
  ⟨203, [1, 2, 5, 7, 8, 10, 11]⟩,
  ⟨135, [1, 2, 4, 5, 7, 8, 10, 14, 17]⟩,
  ⟨196, [4, 5, 6, 8, 11, 13, 14, 15, 17]⟩,
  ⟨197, [1, 2, 3, 4, 5, 7, 9, 10, 15]⟩,
  ⟨71, [1, 2, 4, 5, 7, 8, 10, 14, 15, 16]⟩,
  ⟨79, [1, 2, 4, 5, 6, 7, 10, 11, 13, 14]⟩,
  ⟨251, [1, 2, 5, 8, 9, 10, 11, 13, 14, 15]⟩]

private def checks (w : ℕ × List ℕ) : Bool :=
  (List.range 19).all fun r => decide ((l 4 r ≠ e w.1 r) ↔ r ∈ w.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem physical_table : witnesses.all checks = true := by decide +kernel

private def without (b : ℕ) : List (List ℕ) :=
  witnesses.map fun w => w.2.filter (fun j => j != b)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem omissions : keys.all (fun b => impossible 5 (without b)) = true := by
  decide +kernel

private theorem required_support (p : Plan) (correct : Correct p) (bounded : p.bounded)
    (short : p.depth ≤ 5) : (p.path (west 4)).toFinset = keys.toFinset := by
  let queries := (p.path (west 4)).toFinset
  have card : queries.card ≤ 5 := (List.toFinset_card_le _).trans ((p.length_le _).trans short)
  have hit (w : ℕ × List ℕ) (hw : w ∈ witnesses) : ∃ r ∈ queries, r ∈ w.2 := by
    obtain ⟨r,mem,bad⟩ : ∃ r ∈ p.path (west 4), west 4 r ≠ east w.1 r := by
      by_contra! none
      have eq := p.agrees (west 4) (east w.1) none
      rw [correct.1 4 (by decide), correct.2 w.1] at eq
      contradiction
    have bound := p.in_window bounded _ _ mem
    have check : checks w = true := List.all_eq_true.mp physical_table w hw
    have row := List.all_eq_true.mp check r (List.mem_range.mpr bound)
    have diff : l 4 r ≠ e w.1 r := by rwa [l_phys _ _ bound, e_phys _ _ bound]
    exact ⟨r,List.mem_toFinset.mpr mem,(of_decide_eq_true row).mp diff⟩
  have cover : keys.toFinset ⊆ queries := by
    intro b hb
    by_contra absent
    have test := List.all_eq_true.mp omissions b (List.mem_toFinset.mp hb)
    have too_many := more_than 5 (without b) queries test (by
      intro s hs
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hs
      obtain ⟨r,hr,inside⟩ := hit w hw
      have ne : r ≠ b := by rintro rfl; exact absent hr
      exact ⟨r,hr,List.mem_filter.mpr ⟨inside,by simp [ne]⟩⟩)
    omega
  have five : keys.toFinset.card = 5 := by decide
  exact (Finset.eq_of_subset_of_card_le cover (by omega)).symm

/-- At western radius four, every successful path of length at most five
queries exactly the ages 7, 12, 14, 16 and 18. -/
theorem forced_five (p : Plan) (correct : Correct p) (bounded : p.bounded)
    (short : p.depth ≤ 5) : (p.path (west 4)).toFinset = {7,12,14,16,18} :=
  (required_support p correct bounded short).trans (by decide)

theorem five_necessary (p : Plan) (correct : Correct p) (bounded : p.bounded) :
    5 ≤ p.depth := by
  by_contra! short
  have exactSet := required_support p correct bounded (by omega)
  have count := (List.toFinset_card_le (p.path (west 4))).trans (p.length_le _)
  rw [exactSet, show keys.toFinset.card = 5 by decide] at count
  omega

private theorem support (r : ℕ) (hr : r ∈ keys) :
    r = 7 ∨ r = 12 ∨ r = 14 ∨ r = 16 ∨ r = 18 := by
  simpa only [keys,List.mem_cons,List.not_mem_nil,or_false] using hr

set_option maxRecDepth 8192 in
private theorem shared : ∀ r : Fin 19, r.val = 7 ∨ 12 ≤ r.val →
    l 1 r.val = e 232 r.val := by decide +kernel

private theorem pair_equal (r : ℕ) (hr : r < 19) (late : r = 7 ∨ 12 ≤ r) :
    west 1 r = east 232 r :=
  (l_phys 1 r hr).symm.trans ((shared ⟨r,hr⟩ late).trans (e_phys 232 r hr))

private theorem w4early : west 4 7 = false :=
  (l_phys 4 7 (by decide)).symm.trans (by decide +kernel)
private theorem w1early : west 1 7 = false :=
  (l_phys 1 7 (by decide)).symm.trans (by decide +kernel)

private theorem first_le (r : ℕ) (a b : Plan) (n : ℕ)
    (timed : (Plan.read r a b).fromAge n) (f : ℕ → Bool) (j : ℕ)
    (mem : j ∈ (Plan.read r a b).path f) : r ≤ j :=
  (Plan.read r a b).path_ge r ⟨Nat.le_refl r,timed.2⟩ f j mem

/-- The hard record forces chronological queries 7 and 12. A western radius
one and an eastern radius 232 agree at age 7 and at all ages 12 through 18. -/
theorem six_necessary (p : Plan) (correct : Correct p) (bounded : p.bounded)
    (timed : p.fromAge 0) : 6 ≤ p.depth := by
  by_contra! short
  have exactSet := required_support p correct bounded (by omega)
  have membership (j : ℕ) : j ∈ p.path (west 4) ↔ j ∈ keys := by
    rw [← List.mem_toFinset, exactSet, List.mem_toFinset]
  have seven := (membership 7).mpr (by decide)
  have twelve := (membership 12).mpr (by decide)
  cases p with
  | stop _ => simp [Plan.path] at seven
  | read r a b =>
    have before := first_le r a b 0 timed _ 7 seven
    have allowed := support r ((membership r).mp (by simp [Plan.path]))
    have eq : r = 7 := by omega
    subst r
    have leftTwelve : 12 ∈ a.path (west 4) := by simpa [Plan.path,w4early] using twelve
    cases a with
    | stop _ => simp [Plan.path] at leftTwelve
    | read j c d =>
      have upper := first_le j c d 8 timed.2.1 _ 12 leftTwelve
      have lower : 8 ≤ j := timed.2.1.1
      have inPath : j ∈ (Plan.read 7 (Plan.read j c d) b).path (west 4) := by
        simp [Plan.path,w4early]
      have among := support j ((membership j).mp inPath)
      have eq : j = 12 := by omega
      subst j
      have eEarly : east 232 7 = false := (pair_equal 7 (by decide) (Or.inl rfl)).symm.trans w1early
      have same := (Plan.read 12 c d).agrees (west 1) (east 232) (by
        intro r hr
        have lo := first_le 12 c d 8 timed.2.1 (west 1) r hr
        have hi := (Plan.read 12 c d).in_window bounded.2.1 (west 1) r hr
        exact pair_equal r hi (Or.inr lo))
      have different : (Plan.read 7 (Plan.read 12 c d) b).answer (west 1) ≠
          (Plan.read 7 (Plan.read 12 c d) b).answer (east 232) := by
        rw [correct.1 1 (by decide),correct.2 232]
        decide
      exact different (by simpa only [Plan.answer,w1early,eEarly,Bool.false_eq_true,if_false] using same)

end W51.AdaptiveSign
