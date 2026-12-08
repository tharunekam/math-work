import LocalRules

/-! Certificates for specific forbidden chords, with one simple path per rejected endpoint. -/
namespace W402.LongestPath.Fixed.LocalCertificate.WitnessRoutes
open SimpleGraph W402.EndpointMasks

def follows (board : PackedBoard) (last : Nat) : Nat → List Nat → Bool
  | v, [] => v == last
  | v, w :: xs => (board.rowBits v).testBit w && follows board last w xs

private theorem route_of_follows (board : PackedBoard) (last start : Nat) (xs : List Nat)
    (valid : follows board last start xs = true) : Route board.diagram.neighbors start xs last := by
  induction xs generalizing start with
  | nil =>
    have eq : start = last := by simpa [follows] using valid
    subst last
    exact .stop _
  | cons w xs ih =>
    have pair := Bool.and_eq_true_iff.mp valid
    exact .step ((board.rowBits_mem start w).mp pair.1) (ih w pair.2)

def veto (board : PackedBoard) (u v : Nat) (xs : List Nat) : Bool :=
  decide (xs.length = 3 ∨ xs.length = 7 ∨ xs.length = 15) &&
    (decide ((u :: xs).Nodup) && follows board v u xs)

theorem veto_sound (board : PackedBoard) (u v : Nat) (xs : List Nat)
    (valid : veto board u v xs = true) : (forbiddenEndpoints board.diagram.neighbors u).testBit v = true := by
  obtain ⟨lengths, rest⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨distinct, linked⟩ := Bool.and_eq_true_iff.mp rest
  have simple := List.nodup_cons.mp (of_decide_eq_true distinct)
  have avoids (x : Nat) (mem : x ∈ xs) : (2^u : Nat).testBit x = false := by
    have ne : u ≠ x := fun eq => simple.1 (eq.symm ▸ mem)
    exact Nat.testBit_two_pow_of_ne ne
  have path := (endpoints_iff board.diagram.neighbors xs.length u (2^u) v).mpr
    ⟨xs,rfl,simple.2,avoids,route_of_follows board v u xs linked⟩
  simp only [forbiddenEndpoints, Nat.testBit_or, Bool.or_eq_true_iff]
  rcases of_decide_eq_true lengths with h | h | h
  · exact Or.inl (Or.inl (h ▸ path))
  · exact Or.inl (Or.inr (h ▸ path))
  · exact Or.inr (h ▸ path)

def vetoMask (board : PackedBoard) (u : Nat) (paths : List (List Nat)) : Nat :=
  unionMasks (paths.map fun xs => if veto board u (xs.getLastD u) xs then 2^(xs.getLastD u) else 0)

theorem vetoMask_sound (board : PackedBoard) (u v : Nat) (paths : List (List Nat))
    (hit : (vetoMask board u paths).testBit v = true) :
    (forbiddenEndpoints board.diagram.neighbors u).testBit v = true := by
  obtain ⟨part,member,active⟩ := (member_unionMasks _ v).mp hit
  obtain ⟨xs,_,rfl⟩ := List.mem_map.mp member
  change ((if veto board u (xs.getLastD u) xs = true then 2^(xs.getLastD u) else 0) : Nat).testBit v = true at active
  by_cases yes : veto board u (xs.getLastD u) xs = true
  · rw [if_pos yes,Nat.testBit_two_pow] at active
    have eq : xs.getLastD u = v := of_decide_eq_true active
    exact eq ▸ veto_sound board u (xs.getLastD u) xs yes
  · rw [if_neg yes,Nat.zero_testBit] at active
    contradiction

private theorem old_inside_local (size : Nat) (m f : Bool) (k : Nat → Bool) (v : Nat)
    (h : BoardEdit.old v ∈ BoardEdit.choices size m f k) : v < size := by
  rcases List.mem_append.mp h with head | rest
  · cases m <;> simp_all
  · rcases List.mem_append.mp rest with old | last
    · obtain ⟨j, good, same⟩ := List.mem_map.mp old
      cases same
      exact List.mem_range.mp (List.mem_filter.mp good).1
    · cases f <;> simp_all

private theorem fresh_enabled_local (size : Nat) (m f : Bool) (k : Nat → Bool)
    (h : BoardEdit.fresh ∈ BoardEdit.choices size m f k) : f = true := by
  cases f with
  | true => rfl
  | false =>
    rcases List.mem_append.mp h with head | rest
    · cases m <;> simp_all
    · rcases List.mem_append.mp rest with old | last
      · obtain ⟨j,_,same⟩ := List.mem_map.mp old
        cases same
      · simp at last

def children (board : PackedBoard) (order : Nat) (pivot : Fin board.size)
    (endpointPaths vetoes : List (List Nat)) : List PackedBoard :=
  let d := board.diagram
  let flag := fun j => d.exposed order j (fronts order pivot endpointPaths j)
  let removed := vetoMask board pivot vetoes
  let keep := fun j => d.precheck order pivot flag j && !(removed.testBit j)
  (BoardEdit.choices board.size (d.markTest pivot)
    (decide (board.size < 21 ∧ flag pivot = false)) keep).map (BoardEdit.packed board pivot)

private theorem excluded_member {order : Nat} {boards : List PackedBoard} (all : AllExcluded order boards)
    {board : PackedBoard} (inside : board ∈ boards) : Excluded order board := by
  induction boards with
  | nil => simp at inside
  | cons b bs ih =>
    rcases List.mem_cons.mp inside with rfl | mem
    · exact all.1
    · exact ih all.2 mem

theorem split (order : Nat) (board : PackedBoard) (pivot : Fin board.size)
    (endpointPaths vetoes : List (List Nat))
    (eligible : board.diagram.marked pivot.val = false ∧ (board.diagram.knownRow pivot).card < 3)
    (casesOut : List PackedBoard) (computed : children board order pivot endpointPaths vetoes = casesOut)
    (all : AllExcluded order casesOut) : Excluded order board := by
  intro V _ G _ a b rules maximal live
  obtain ⟨real⟩ := live
  let d := board.diagram
  let flag := fun j => d.exposed order j (fronts order pivot endpointPaths j)
  let removed := vetoMask board pivot vetoes
  let keep := fun j => d.precheck order pivot flag j && !(removed.testBit j)
  let fresh := decide (board.size < 21 ∧ flag pivot = false)
  have endpoints (i : Fin d.size) (h : flag i.val = true) (w : V) (edge : G.Adj (real.name i) w) :
      ∃ j : Fin d.size, j.val < order ∧ real.name j = w :=
    Diagram.cover_exposed_endpoint real order i (fronts order pivot endpointPaths i) h maximal edge
  have old (i : Fin d.size) (missing : d.edge pivot.val i.val = false)
      (actual : G.Adj (real.name pivot) (real.name i)) : keep i.val = true := by
    have allowed := Diagram.geometric_of_actual G real order pivot i flag endpoints
      rules.near rules.independent missing actual
    have pre : d.precheck order pivot flag i.val = true := by
      simpa only [Diagram.precheck, dif_pos i.isLt] using allowed
    have clean : removed.testBit i = false := by
      cases mark : removed.testBit i with
      | false => rfl
      | true =>
        have hit := vetoMask_sound board pivot i vetoes mark
        have hp : pivot.val < d.size := pivot.isLt
        have edge : G.Adj (d.label real (real.name pivot) pivot) (d.label real (real.name pivot) i) := by
          simpa only [Diagram.label, dif_pos hp, dif_pos i.isLt] using actual
        have absent := Diagram.real_target_survives_cycles G real (real.name pivot) pivot.isLt rules.free edge
        rw [hit] at absent
        contradiction
    simp [keep,pre,clean]
  have newOK (room : d.size < 21) (w : V) (edge : G.Adj (real.name pivot) w)
      (unused : ∀ i, real.name i ≠ w) : fresh = true := by
    apply decide_eq_true
    refine ⟨room, ?_⟩
    cases h : flag pivot with
    | false => rfl
    | true =>
      obtain ⟨i, _, same⟩ := endpoints pivot h w edge
      exact (unused i same).elim
  obtain ⟨child,member,⟨placed⟩⟩ := Diagram.children_cover G real pivot (d.markTest pivot) fresh keep
    (rules.floor _) eligible.2 rules.cap
    (Diagram.markTest_of_two G real pivot a b rules.exceptions rules.separated rules.near eligible.1)
    old newOK
  rw [← BoardEdit.choices_diagram d pivot.val (d.markTest pivot) fresh keep] at member
  obtain ⟨edit,selected,rfl⟩ := List.mem_map.mp member
  have member' : BoardEdit.packed board pivot.val edit ∈ casesOut := by
    rw [← computed]
    exact List.mem_map.mpr ⟨edit,selected,rfl⟩
  apply excluded_member all member' G rules maximal
  have cap : board.size ≤ 21 := by
    have size := Fintype.card_le_of_injective real.name real.name.injective
    rw [Fintype.card_fin] at size
    exact size.trans rules.cap
  cases edit with
  | confirm => exact board.real_confirm pivot.val placed
  | old v =>
    have inside := old_inside_local _ _ _ _ _ selected
    exact board.real_old cap pivot ⟨v,inside⟩ placed
  | fresh =>
    have enabled := fresh_enabled_local _ _ _ _ selected
    have room : board.size < 21 := (of_decide_eq_true enabled).1
    exact board.real_fresh room pivot placed

end W402.LongestPath.Fixed.LocalCertificate.WitnessRoutes
