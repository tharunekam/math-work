import Std

set_option maxHeartbeats 50000

namespace FourTermInterval.PhysicalSearch

def Free (s : Nat → Bool) (n : Nat) : Prop :=
  ∀ a d, 0 < d → a + 3*d < n → s a = true → s (a+d) = true →
    s (a+2*d) = true → s (a+3*d) = true → False

def count (s : Nat → Bool) (start : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (if s start then 1 else 0) + count s (start+1) n

private theorem count_add (s : Nat → Bool) (a n m : Nat) :
    count s a (n+m) = count s a n + count s (a+n) m := by
  induction n generalizing a with
  | zero => simp [count]
  | succ n ih =>
    rw [Nat.succ_add, count, count, ih]
    rw [show a+1+n = a+(n+1) by omega]
    omega

private theorem count_shift (s : Nat → Bool) (a i n : Nat) :
    count (fun j => s (a+j)) i n = count s (a+i) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [count, ih, Nat.add_assoc]

private theorem count_mono (s t : Nat → Bool) (i n : Nat)
    (dom : ∀ j, i ≤ j → j < i+n → s j = true → t j = true) :
    count s i n ≤ count t i n := by
  induction n generalizing i with
  | zero => simp [count]
  | succ n ih =>
    have tail := ih (i+1) (fun j lo hi => dom j (by omega) (by omega))
    have here := dom i (by omega) (by omega)
    have head : (if s i then 1 else 0) ≤ (if t i then 1 else 0) := by
      by_cases hs : s i = true
      · simp [hs, here hs]
      · simp [Bool.eq_false_iff.mpr hs]
    exact Nat.add_le_add head tail

def Supported (s : Nat → Bool) (w : Nat) : Prop :=
  ∀ i, i < 15 → s i = true → w.testBit i = true

def BlockBound (w b : Nat) : Prop :=
  ∀ s, Free s 15 → Supported s w → count s 0 15 ≤ b

theorem block_leaf {w b : Nat} (cap : count w.testBit 0 15 ≤ b) : BlockBound w b := by
  intro s _ support
  exact Nat.le_trans (count_mono s w.testBit 0 15 (fun j _ hj => support j hj)) cap

private theorem supported_erase {s : Nat → Bool} {w j : Nat} (h : Supported s w)
    (off : s j ≠ true) : Supported s (w ^^^ 2^j) := by
  intro i hi hit
  have ne : j ≠ i := by intro eq; subst i; exact off hit
  simpa only [Nat.testBit_xor, Nat.testBit_two_pow, decide_eq_false ne, Bool.xor_false] using h i hi hit

/-- Every free subset omits at least one of these four sites. The four hypotheses
can refer to shared earlier masks in a certificate of all 15-site capacities. -/
theorem block_progression {w b a d : Nat} (positive : d > 0) (inside : a+3*d < 15)
    (h0 : BlockBound (w ^^^ 2^a) b) (h1 : BlockBound (w ^^^ 2^(a+d)) b)
    (h2 : BlockBound (w ^^^ 2^(a+2*d)) b) (h3 : BlockBound (w ^^^ 2^(a+3*d)) b) :
    BlockBound w b := by
  intro s free support
  by_cases s0 : s a = true
  · by_cases s1 : s (a+d) = true
    · by_cases s2 : s (a+2*d) = true
      · by_cases s3 : s (a+3*d) = true
        · exact (free a d positive inside s0 s1 s2 s3).elim
        · exact h3 s free (supported_erase support s3)
      · exact h2 s free (supported_erase support s2)
    · exact h1 s free (supported_erase support s1)
  · exact h0 s free (supported_erase support s0)

def LeftKnown (s : Nat → Bool) (left : Nat) : Prop :=
  ∀ i, i < 45 → left.testBit i = true → s i = true

structure AtNode (s : Nat → Bool) (picked available : Nat) : Prop where
  taken : ∀ i, i < 45 → picked.testBit i = true → s (45+i) = true
  covered : ∀ i, i < 45 → s (45+i) = true → picked.testBit i = true ∨ available.testBit i = true

def NodeBound (left picked available b : Nat) : Prop :=
  ∀ s, Free s 90 → LeftKnown s left → AtNode s picked available → count s 45 45 ≤ b

def slice (w start : Nat) := (w >>> start) % 2^15

private def remaining (s : Nat → Bool) (picked i : Nat) := s (45+i) && !(picked.testBit i)

private theorem count_partition (s : Nat → Bool) (picked i n : Nat) :
    count (fun j => s (45+j)) i n ≤ count picked.testBit i n + count (remaining s picked) i n := by
  induction n generalizing i with
  | zero => simp [count]
  | succ n ih =>
    have tail := ih (i+1)
    have head : (if s (45+i) then 1 else 0) ≤
        (if picked.testBit i then 1 else 0) + (if remaining s picked i then 1 else 0) := by
      cases hs : s (45+i) <;> cases hw : picked.testBit i <;> simp [remaining, hs, hw]
    simp only [count]
    have combined := Nat.add_le_add head tail
    omega

private theorem remaining_slice {s : Nat → Bool} {picked available : Nat}
    (free : Free s 90) (node : AtNode s picked available) (j b : Nat) (fits : j+15 ≤ 45)
    (bound : BlockBound (slice available j) b) : count (remaining s picked) j 15 ≤ b := by
  let q i := remaining s picked (j+i)
  have qfree : Free q 15 := by
    intro a d hd ha h0 h1 h2 h3
    have occupied (i : Nat) (hit : q i = true) : s (45+(j+i)) = true := (Bool.and_eq_true_iff.mp hit).1
    apply free (45+(j+a)) d hd (by omega)
    · exact occupied a h0
    · simpa only [Nat.add_assoc] using occupied (a+d) h1
    · simpa only [Nat.add_assoc] using occupied (a+2*d) h2
    · simpa only [Nat.add_assoc] using occupied (a+3*d) h3
  have qsupport : Supported q (slice available j) := by
    intro i hi hit
    have h := Bool.and_eq_true_iff.mp hit
    have cover := node.covered (j+i) (by omega) h.1
    have no : picked.testBit (j+i) = false := by simpa using h.2
    have hav : available.testBit (j+i) = true := cover.resolve_left (by simp [no])
    simpa only [slice, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and,
      Nat.testBit_shiftRight] using hav
  have cap := bound q qfree qsupport
  simpa only [q, count_shift, Nat.add_zero] using cap

/-- Prune a physical 45-site right-search node using three disjoint exact local capacities. -/
theorem prune_three {left picked available b x y z : Nat}
    (hx : BlockBound (slice available 0) x) (hy : BlockBound (slice available 15) y)
    (hz : BlockBound (slice available 30) z) (total : count picked.testBit 0 45+x+y+z ≤ b) :
    NodeBound left picked available b := by
  intro s free _ node
  have cap0 := remaining_slice free node 0 x (by decide) hx
  have cap1 := remaining_slice free node 15 y (by decide) hy
  have cap2 := remaining_slice free node 30 z (by decide) hz
  have first := count_add (remaining s picked) 0 15 30
  have second := count_add (remaining s picked) 15 15 15
  have split := count_partition s picked 0 45
  rw [count_shift] at split
  simp only [Nat.reduceAdd] at first second split
  omega

private theorem forget {s : Nat → Bool} {picked available j : Nat}
    (parent : AtNode s picked available) (off : s (45+j) ≠ true) :
    AtNode s picked (available ^^^ 2^j) := by
  refine ⟨parent.taken, ?_⟩
  intro i hi hit
  have ne : j ≠ i := by intro eq; subst i; exact off hit
  simpa only [Nat.testBit_xor, Nat.testBit_two_pow, decide_eq_false ne, Bool.xor_false]
    using parent.covered i hi hit

def forced (left picked i : Nat) := if i < 45 then left.testBit i else picked.testBit (i-45)

private theorem forced_mem {s : Nat → Bool} {left picked available i : Nat}
    (known : LeftKnown s left) (node : AtNode s picked available) (inside : i < 90)
    (hit : forced left picked i = true) : s i = true := by
  by_cases lo : i < 45
  · exact known i lo (by simpa only [forced, if_pos lo] using hit)
  · have h := node.taken (i-45) (by omega) (by simpa only [forced, if_neg lo] using hit)
    rwa [show 45+(i-45)=i by omega] at h

/-- If the first three physical sites of a progression are occupied, drop its last site. -/
theorem exclude_fourth {left picked available b a d : Nat}
    (pos : d > 0) (lo : 45 ≤ a+3*d) (hi : a+3*d < 90)
    (ha : forced left picked a = true) (hb : forced left picked (a+d) = true)
    (hc : forced left picked (a+2*d) = true)
    (rest : NodeBound left picked (available ^^^ 2^(a+3*d-45)) b) :
    NodeBound left picked available b := by
  intro s free known node
  apply rest s free known
  apply forget node
  rw [show 45+(a+3*d-45) = a+3*d by omega]
  exact free a d pos hi (forced_mem known node (by omega) ha)
    (forced_mem known node (by omega) hb) (forced_mem known node (by omega) hc)

theorem branch {left picked available b j : Nat}
    (off : NodeBound left picked (available ^^^ 2^j) b)
    (onBranch : NodeBound left (picked ||| 2^j) (available ^^^ 2^j) b) :
    NodeBound left picked available b := by
  intro s free known node
  by_cases hit : s (45+j) = true
  · apply onBranch s free known
    constructor
    · intro i hi pickedHere
      by_cases eq : j = i
      · simpa only [←eq] using hit
      · apply node.taken i hi
        simpa only [Nat.testBit_or, Nat.testBit_two_pow, decide_eq_false eq, Bool.or_false] using pickedHere
    · intro i hi selected
      by_cases eq : j = i
      · exact Or.inl (by simp [Nat.testBit_or, Nat.testBit_two_pow, eq])
      · simpa only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, decide_eq_false eq,
          Bool.or_false, Bool.xor_false] using node.covered i hi selected
  · exact off s free known (forget node hit)

theorem root_bound {left b : Nat} (bound : NodeBound left 0 35184372088831 b)
    (s : Nat → Bool) (free : Free s 90) (known : LeftKnown s left) : count s 45 45 ≤ b := by
  apply bound s free known
  constructor
  · intro i _ hit
    simp at hit
  · intro i hi _
    have all : ∀ j : Fin 45, (35184372088831 : Nat).testBit j = true := by decide +kernel
    exact Or.inr (all ⟨i, hi⟩)

end FourTermInterval.PhysicalSearch

namespace FourTermInterval.PhysicalSearch

inductive LocalCertificate where
  | leaf
  | cut (a d : Nat) (c0 c1 c2 c3 : LocalCertificate)

def LocalCertificate.verify : LocalCertificate → Nat → Nat → Bool
  | .leaf, w, b => decide (count w.testBit 0 15 ≤ b)
  | .cut a d c0 c1 c2 c3, w, b =>
    decide (0 < d ∧ a+3*d < 15) &&
    (c0.verify (w ^^^ 2^a) b && (c1.verify (w ^^^ 2^(a+d)) b &&
     (c2.verify (w ^^^ 2^(a+2*d)) b && c3.verify (w ^^^ 2^(a+3*d)) b)))

theorem LocalCertificate.sound (c : LocalCertificate) (w b : Nat) (ok : c.verify w b = true) :
    BlockBound w b := by
  induction c generalizing w with
  | leaf => exact block_leaf (of_decide_eq_true ok)
  | cut a d c0 c1 c2 c3 h0 h1 h2 h3 =>
    simp only [LocalCertificate.verify, Bool.and_eq_true_iff, decide_eq_true_eq] at ok
    exact block_progression ok.1.1 ok.1.2 (h0 _ ok.2.1) (h1 _ ok.2.2.1)
      (h2 _ ok.2.2.2.1) (h3 _ ok.2.2.2.2)

/-- Six-bit preorder code. Zero marks a leaf and other digits encode base and step. -/
def readLocal : Nat → Nat → LocalCertificate × Nat
  | 0, bits => (.leaf, bits)
  | depth+1, bits =>
    let tag := bits % 64
    let rest := bits >>> 6
    if tag=0 then (.leaf, rest)
    else
      let (c0, r0) := readLocal depth rest
      let (c1, r1) := readLocal depth r0
      let (c2, r2) := readLocal depth r1
      let (c3, r3) := readLocal depth r2
      (.cut ((tag-1)%16) ((tag-1)/16+1) c0 c1 c2 c3, r3)

theorem packed_bound (w b depth bits : Nat)
    (ok : (readLocal depth bits).1.verify w b = true) : BlockBound w b :=
  LocalCertificate.sound _ _ _ ok

end FourTermInterval.PhysicalSearch

namespace FourTermInterval.PhysicalSearch.Samples

theorem packed_0 : BlockBound 0 0 :=
  packed_bound 0 0 1 0x0 (by decide +kernel)

theorem packed_32672 : BlockBound 32672 7 :=
  packed_bound 32672 7 3 0xc0000002c000000a000000248 (by decide +kernel)

theorem packed_32767 : BlockBound 32767 10 :=
  packed_bound 32767 10 6 0x190000005c00000150000004d100000044000001100000044000001130000001100000044000001100000030b00000044000001100000030000000b28900000058000001600000058000003130000001900000088000001900000030b00000058000002200000030000000b28000001900000030000000b00000028920000001100000044000001100000030b00000044000001100000030000000b28000001100000030000000b00000028900000030000000b00000028000000920700000058000003200000030000000b28000001700000030000000b00000028900000030000000b00000028000000920000000b00000028000000900000020718500000048000001200000048000001230000001200000048000001200000030b00000048000001200000030000000b28000001900000030000000b00000028920000001500000054000001500000030b00000060000002100000030000000b28000001500000030000000b00000028900000030000000b00000028000000920700000048000001200000030000000b28000001700000030000000b00000028900000030000000b00000028000000920000000b00000028000000900000020718000001500000030000000b00000028900000030000000b00000028000000920000000b00000028000000900000020700000028000000900000020000000718510000001100000044000001100000030b00000044000001100000030000000b28000001100000030000000b00000028900000030000000b00000028000000920700000050000001400000030000000b28000001700000030000000b00000028900000030000000b00000028000000920000000b00000028000000900000020718000001100000030000000b00000028900000030000000b00000028000000920000000b00000028000000900000020700000028000000900000020000000718500000030000000b00000028000000920000000b00000028000000900000020700000028000000900000020000000718000000900000020000000700000018510300000048000001200000030000000b28000001700000030000000b00000028900000030000000b00000028000000920000000b00000028000000900000020718000001300000030000000b00000028900000030000000b00000028000000920000000b00000028000000900000020700000028000000900000020000000718500000030000000b00000028000000920000000b00000028000000900000020700000028000000900000020000000718000000900000020000000700000018510000000b000000280000009000000207000000280000009000000200000007180000009000000200000007000000185000000200000007000000180000005103081 (by decide +kernel)

private theorem pruned_32607634003623 : NodeBound 32607634003623 0 35184368943104 17 :=
  prune_three packed_0 packed_32672 packed_32767 (by decide +kernel)

private theorem node_32607634003623_35184371040256 : NodeBound 32607634003623 0 35184371040256 17 :=
  exclude_fourth (a := 0) (d := 22) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) pruned_32607634003623

private theorem node_32607634003623_35184371564544 : NodeBound 32607634003623 0 35184371564544 17 :=
  exclude_fourth (a := 1) (d := 21) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607634003623_35184371040256

private theorem node_32607634003623_35184371826688 : NodeBound 32607634003623 0 35184371826688 17 :=
  exclude_fourth (a := 0) (d := 21) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607634003623_35184371564544

private theorem node_32607634003623_35184371957760 : NodeBound 32607634003623 0 35184371957760 17 :=
  exclude_fourth (a := 2) (d := 20) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607634003623_35184371826688

private theorem node_32607634003623_35184371974144 : NodeBound 32607634003623 0 35184371974144 17 :=
  exclude_fourth (a := 2) (d := 19) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607634003623_35184371957760

private theorem node_32607634003623_35184372039680 : NodeBound 32607634003623 0 35184372039680 17 :=
  exclude_fourth (a := 10) (d := 17) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607634003623_35184371974144

private theorem node_32607634003623_35184372072448 : NodeBound 32607634003623 0 35184372072448 17 :=
  exclude_fourth (a := 9) (d := 17) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607634003623_35184372039680

private theorem node_32607634003623_35184372074496 : NodeBound 32607634003623 0 35184372074496 17 :=
  exclude_fourth (a := 5) (d := 17) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607634003623_35184372072448

private theorem node_32607634003623_35184372082688 : NodeBound 32607634003623 0 35184372082688 17 :=
  exclude_fourth (a := 10) (d := 16) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607634003623_35184372074496

private theorem node_32607634003623_35184372086784 : NodeBound 32607634003623 0 35184372086784 17 :=
  exclude_fourth (a := 12) (d := 15) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607634003623_35184372082688

private theorem node_32607634003623_35184372087808 : NodeBound 32607634003623 0 35184372087808 17 :=
  exclude_fourth (a := 10) (d := 15) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607634003623_35184372086784

private theorem node_32607634003623_35184372087936 : NodeBound 32607634003623 0 35184372087936 17 :=
  exclude_fourth (a := 7) (d := 15) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607634003623_35184372087808

private theorem node_32607634003623_35184372087968 : NodeBound 32607634003623 0 35184372087968 17 :=
  exclude_fourth (a := 5) (d := 15) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607634003623_35184372087936

private theorem node_32607634003623_35184372088480 : NodeBound 32607634003623 0 35184372088480 17 :=
  exclude_fourth (a := 12) (d := 14) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607634003623_35184372087968

private theorem node_32607634003623_35184372088496 : NodeBound 32607634003623 0 35184372088496 17 :=
  exclude_fourth (a := 7) (d := 14) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607634003623_35184372088480

private theorem node_32607634003623_35184372088504 : NodeBound 32607634003623 0 35184372088504 17 :=
  exclude_fourth (a := 9) (d := 13) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607634003623_35184372088496

private theorem node_32607634003623_35184372088760 : NodeBound 32607634003623 0 35184372088760 17 :=
  exclude_fourth (a := 26) (d := 9) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607634003623_35184372088504

private theorem node_32607634003623_35184372088824 : NodeBound 32607634003623 0 35184372088824 17 :=
  exclude_fourth (a := 27) (d := 8) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607634003623_35184372088760

private theorem node_32607634003623_35184372088828 : NodeBound 32607634003623 0 35184372088828 17 :=
  exclude_fourth (a := 35) (d := 4) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607634003623_35184372088824

private theorem node_32607634003623_35184372088830 : NodeBound 32607634003623 0 35184372088830 17 :=
  exclude_fourth (a := 40) (d := 2) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607634003623_35184372088828

private theorem node_32607634003623_35184372088831 : NodeBound 32607634003623 0 35184372088831 17 :=
  exclude_fourth (a := 42) (d := 1) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607634003623_35184372088830

theorem population_22 : count (fun i => (32607634003623 : Nat).testBit i) 0 45 = 22 := by decide +kernel

theorem right_of_left22 (s : Nat → Bool) (free : Free s 90) (known : LeftKnown s 32607634003623) :
    count s 45 45 ≤ 17 := root_bound node_32607634003623_35184372088831 s free known

#print axioms population_22
#print axioms right_of_left22

private theorem pruned_32607633938087 : NodeBound 32607633938087 0 35184368943104 17 :=
  prune_three packed_0 packed_32672 packed_32767 (by decide +kernel)

private theorem node_32607633938087_35184371040256 : NodeBound 32607633938087 0 35184371040256 17 :=
  exclude_fourth (a := 0) (d := 22) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) pruned_32607633938087

private theorem node_32607633938087_35184371564544 : NodeBound 32607633938087 0 35184371564544 17 :=
  exclude_fourth (a := 1) (d := 21) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607633938087_35184371040256

private theorem node_32607633938087_35184371826688 : NodeBound 32607633938087 0 35184371826688 17 :=
  exclude_fourth (a := 0) (d := 21) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607633938087_35184371564544

private theorem node_32607633938087_35184371957760 : NodeBound 32607633938087 0 35184371957760 17 :=
  exclude_fourth (a := 2) (d := 20) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607633938087_35184371826688

private theorem node_32607633938087_35184371974144 : NodeBound 32607633938087 0 35184371974144 17 :=
  exclude_fourth (a := 2) (d := 19) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607633938087_35184371957760

private theorem node_32607633938087_35184372039680 : NodeBound 32607633938087 0 35184372039680 17 :=
  exclude_fourth (a := 10) (d := 17) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607633938087_35184371974144

private theorem node_32607633938087_35184372072448 : NodeBound 32607633938087 0 35184372072448 17 :=
  exclude_fourth (a := 9) (d := 17) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607633938087_35184372039680

private theorem node_32607633938087_35184372074496 : NodeBound 32607633938087 0 35184372074496 17 :=
  exclude_fourth (a := 5) (d := 17) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607633938087_35184372072448

private theorem node_32607633938087_35184372082688 : NodeBound 32607633938087 0 35184372082688 17 :=
  exclude_fourth (a := 10) (d := 16) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607633938087_35184372074496

private theorem node_32607633938087_35184372086784 : NodeBound 32607633938087 0 35184372086784 17 :=
  exclude_fourth (a := 12) (d := 15) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607633938087_35184372082688

private theorem node_32607633938087_35184372087808 : NodeBound 32607633938087 0 35184372087808 17 :=
  exclude_fourth (a := 10) (d := 15) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607633938087_35184372086784

private theorem node_32607633938087_35184372087936 : NodeBound 32607633938087 0 35184372087936 17 :=
  exclude_fourth (a := 7) (d := 15) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607633938087_35184372087808

private theorem node_32607633938087_35184372087968 : NodeBound 32607633938087 0 35184372087968 17 :=
  exclude_fourth (a := 5) (d := 15) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607633938087_35184372087936

private theorem node_32607633938087_35184372088480 : NodeBound 32607633938087 0 35184372088480 17 :=
  exclude_fourth (a := 12) (d := 14) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607633938087_35184372087968

private theorem node_32607633938087_35184372088496 : NodeBound 32607633938087 0 35184372088496 17 :=
  exclude_fourth (a := 7) (d := 14) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607633938087_35184372088480

private theorem node_32607633938087_35184372088504 : NodeBound 32607633938087 0 35184372088504 17 :=
  exclude_fourth (a := 9) (d := 13) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607633938087_35184372088496

private theorem node_32607633938087_35184372088760 : NodeBound 32607633938087 0 35184372088760 17 :=
  exclude_fourth (a := 26) (d := 9) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607633938087_35184372088504

private theorem node_32607633938087_35184372088824 : NodeBound 32607633938087 0 35184372088824 17 :=
  exclude_fourth (a := 27) (d := 8) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607633938087_35184372088760

private theorem node_32607633938087_35184372088828 : NodeBound 32607633938087 0 35184372088828 17 :=
  exclude_fourth (a := 35) (d := 4) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607633938087_35184372088824

private theorem node_32607633938087_35184372088830 : NodeBound 32607633938087 0 35184372088830 17 :=
  exclude_fourth (a := 40) (d := 2) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607633938087_35184372088828

private theorem node_32607633938087_35184372088831 : NodeBound 32607633938087 0 35184372088831 17 :=
  exclude_fourth (a := 42) (d := 1) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) node_32607633938087_35184372088830

theorem population_21 : count (fun i => (32607633938087 : Nat).testBit i) 0 45 = 21 := by decide +kernel

theorem right_of_left21 (s : Nat → Bool) (free : Free s 90) (known : LeftKnown s 32607633938087) :
    count s 45 45 ≤ 17 := root_bound node_32607633938087_35184372088831 s free known

#print axioms population_21
#print axioms right_of_left21

#print axioms block_progression
#print axioms prune_three
#print axioms exclude_fourth
#print axioms branch
#print axioms packed_bound

end FourTermInterval.PhysicalSearch.Samples
