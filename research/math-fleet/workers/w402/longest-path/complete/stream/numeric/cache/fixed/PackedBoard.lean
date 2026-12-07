import DiagramChildren
import EndpointMasks

namespace W402.LongestPath

structure PackedBoard where
  size : Nat
  edges : Nat
  marks : Nat

def PackedBoard.diagram (b : PackedBoard) : Diagram :=
  ⟨b.size, fun i j => b.edges.testBit (22*i+j), b.marks.testBit⟩

private theorem bit_coordinate {i j u v : Nat} (hj : j < 22) (hv : v < 22)
    (hit : (2^(22*u+v) : Nat).testBit (22*i+j) = true) : i=u ∧ j=v := by
  have eq : 22*u+v = 22*i+j := by
    by_contra different
    rw [Nat.testBit_two_pow] at hit
    simp_all
  omega

private theorem bit_label {i u : Nat} (hit : (2^u : Nat).testBit i = true) : i=u := by
  by_contra different
  rw [Nat.testBit_two_pow] at hit
  simp_all

def flags (n : Nat) (test : Nat → Bool) : Nat :=
  W402.EndpointMasks.unionMasks ((List.range n).map fun i => if test i then 2^i else 0)

def edgeFlags (n : Nat) (test : Nat → Nat → Bool) : Nat :=
  W402.EndpointMasks.unionMasks ((List.range n).flatMap fun i =>
    (List.range n).map fun j => if test i j then 2^(22*i+j) else 0)

theorem flags_true {n i : Nat} {test : Nat → Bool} (hit : (flags n test).testBit i = true) :
    i < n ∧ test i = true := by
  obtain ⟨word, member, bit⟩ := (W402.EndpointMasks.member_unionMasks _ _).mp hit
  obtain ⟨j, inside, rfl⟩ := List.mem_map.mp member
  cases active : test j with
  | false => simp [active] at bit
  | true =>
    have eq : i = j := bit_label (by simpa [active] using bit)
    subst i
    exact ⟨List.mem_range.mp inside, active⟩

theorem edgeFlags_true {n i j : Nat} (cap : n ≤ 21) (hj : j < 22) {test : Nat → Nat → Bool}
    (hit : (edgeFlags n test).testBit (22*i+j) = true) : i<n ∧ j<n ∧ test i j = true := by
  obtain ⟨word, member, bit⟩ := (W402.EndpointMasks.member_unionMasks _ _).mp hit
  obtain ⟨u, hu, member⟩ := List.mem_flatMap.mp member
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp member
  have below := List.mem_range.mp hv
  cases active : test u v with
  | false => simp [active] at bit
  | true =>
    have eq : i=u ∧ j=v := bit_coordinate hj (by omega : v < 22) (by simpa [active] using bit)
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨List.mem_range.mp hu, below, active⟩

def PackedBoard.pack (d : Diagram) : PackedBoard :=
  ⟨d.size, edgeFlags d.size d.edge, flags d.size d.marked⟩

theorem PackedBoard.real_pack {V : Type*} {R : V → V → Prop} {degree : V → Nat}
    {d : Diagram} (cap : d.size ≤ 21) (live : d.Real R degree) :
    Nonempty ((pack d).diagram.Real R degree) := by
  refine ⟨⟨live.name, ?_, ?_⟩⟩
  · intro i j hit
    have hj : j.val < 22 := by have := j.isLt; change j.val < d.size at this; omega
    exact live.holds i j (edgeFlags_true cap hj hit).2.2
  · intro i hit
    exact live.two i (flags_true hit).2

def PackedBoard.confirmTwo (b : PackedBoard) (u : Nat) : PackedBoard :=
  {b with marks := b.marks ||| 2^u}

def PackedBoard.addOld (b : PackedBoard) (u v : Nat) : PackedBoard :=
  {b with edges := (b.edges ||| 2^(22*u+v)) ||| 2^(22*v+u)}

def PackedBoard.addFresh (b : PackedBoard) (u : Nat) : PackedBoard :=
  let kept := b.edges &&& edgeFlags b.size (fun _ _ => true)
  let marked := b.marks &&& flags b.size (fun _ => true)
  ⟨b.size+1, (kept ||| 2^(22*u+b.size)) ||| 2^(22*b.size+u), marked⟩

theorem PackedBoard.real_confirm {V : Type*} {R : V → V → Prop} {degree : V → Nat}
    (b : PackedBoard) (u : Nat) (live : (b.diagram.confirmTwo u).Real R degree) :
    Nonempty ((b.confirmTwo u).diagram.Real R degree) := by
  refine ⟨⟨live.name, live.holds, ?_⟩⟩
  intro i hit
  apply live.two
  change (b.marks.testBit i.val || decide (i.val=u)) = true
  apply Bool.or_eq_true_iff.mpr
  change (b.marks ||| 2^u).testBit i.val = true at hit
  rw [Nat.testBit_or] at hit
  rcases Bool.or_eq_true_iff.mp hit with old | extra
  · exact Or.inl old
  · exact Or.inr (decide_eq_true (bit_label extra))

theorem PackedBoard.real_old {V : Type*} {R : V → V → Prop} {degree : V → Nat}
    (b : PackedBoard) (cap : b.size ≤ 21) (u v : Fin b.size) (live : (b.diagram.addOld u v).Real R degree) :
    Nonempty ((b.addOld u v).diagram.Real R degree) := by
  refine ⟨⟨live.name, ?_, live.two⟩⟩
  intro i j hit
  have hu := u.isLt
  have hv := v.isLt
  have hj : j.val < 22 := by have := j.isLt; change j.val < b.size at this; omega
  change ((b.edges ||| 2^(22*u.val+v.val)) ||| 2^(22*v.val+u.val)).testBit (22*i.val+j.val) = true at hit
  rw [Nat.testBit_or, Nat.testBit_or] at hit
  apply live.holds
  change (b.edges.testBit (22*i.val+j.val) || decide ((i.val=u.val ∧ j.val=v.val) ∨ (i.val=v.val ∧ j.val=u.val))) = true
  apply Bool.or_eq_true_iff.mpr
  rcases Bool.or_eq_true_iff.mp hit with prior | backward
  · rcases Bool.or_eq_true_iff.mp prior with old | forward
    · exact Or.inl old
    · exact Or.inr (decide_eq_true (Or.inl (bit_coordinate hj (by omega) forward)))
  · exact Or.inr (decide_eq_true (Or.inr (bit_coordinate hj (by omega) backward)))

theorem PackedBoard.real_fresh {V : Type*} {R : V → V → Prop} {degree : V → Nat}
    (b : PackedBoard) (cap : b.size < 21) (u : Fin b.size) (live : (b.diagram.addFresh u).Real R degree) :
    Nonempty ((b.addFresh u).diagram.Real R degree) := by
  refine ⟨⟨live.name, ?_, ?_⟩⟩
  · intro i j hit
    have hu := u.isLt
    have hj : j.val < 22 := by have := j.isLt; change j.val < b.size+1 at this; omega
    let addr := 22*i.val+j.val
    change (((b.edges &&& edgeFlags b.size (fun _ _ => true)) ||| 2^(22*u.val+b.size)) ||| 2^(22*b.size+u.val)).testBit addr = true at hit
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_and] at hit
    apply live.holds
    apply Bool.or_eq_true_iff.mpr
    rcases Bool.or_eq_true_iff.mp hit with prior | backward
    · rcases Bool.or_eq_true_iff.mp prior with saved | forward
      · obtain ⟨edge,mask⟩ := Bool.and_eq_true_iff.mp saved
        obtain ⟨hi,hj,_⟩ := edgeFlags_true (by omega : b.size ≤ 21) hj mask
        exact Or.inl (Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hi,hj⟩,edge⟩)
      · exact Or.inr (decide_eq_true (Or.inl (bit_coordinate hj (by omega) forward)))
    · exact Or.inr (decide_eq_true (Or.inr (bit_coordinate hj (by omega) backward)))
  · intro i hit
    change (b.marks &&& flags b.size (fun _ => true)).testBit i.val = true at hit
    rw [Nat.testBit_and] at hit
    obtain ⟨old, mask⟩ := Bool.and_eq_true_iff.mp hit
    exact live.two i (Bool.and_eq_true_iff.mpr ⟨decide_eq_true (flags_true mask).1,old⟩)

end W402.LongestPath

#print axioms W402.LongestPath.PackedBoard.real_pack
#print axioms W402.LongestPath.PackedBoard.real_confirm
#print axioms W402.LongestPath.PackedBoard.real_old
#print axioms W402.LongestPath.PackedBoard.real_fresh
