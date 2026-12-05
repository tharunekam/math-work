import UnitCover

namespace Erdos142Interval90.UnitCover
open FourTermInterval

/-- Sixteen possible values per entry encode the populations of all 256 bytes. -/
private def lookup (x : Nat) : Nat :=
  (95125173855764218123276304889944061997689682402263585766959741291920687686033329201817409157123347502415384089435969498586180241031507595463600295898153685276653211633572815512294064538494957912327413386667662218713394765509704508661031522276467630197481635010039778342554499416459730172574551513689147646224 >>> (4*x)) % 16

set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem byte_table : ∀ x : Fin 256, lookup x.val = count x.val.testBit 0 8 := by
  decide +kernel

private theorem final_table : ∀ x : Fin 4, lookup x.val = count x.val.testBit 0 2 := by
  decide +kernel

private theorem congr_window {p q : Nat → Bool} (i n : Nat)
    (same : ∀ j, i ≤ j → j < i+n → p j = q j) : count p i n = count q i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [count]
    rw [same i (by omega) (by omega), ih (i+1) (fun j lo hi => same j (by omega) (by omega))]

private theorem low_bits (m w : Nat) :
    count (m % 2^w).testBit 0 w = count m.testBit 0 w := by
  apply congr_window
  intro j _ hi
  have small : j < w := by omega
  simp only [Nat.testBit_mod_two_pow,decide_eq_true small,Bool.true_and]

private theorem shift_window (m i j n : Nat) :
    count (m >>> i).testBit j n = count m.testBit (i+j) n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    simp only [count,Nat.testBit_shiftRight,ih,Nat.add_assoc]

private theorem join_count (s : Nat → Bool) (i a b : Nat) :
    count s i (a+b) = count s i a + count s (i+a) b := by
  induction a generalizing i with
  | zero => simp [count]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [count,ih,show i+1+a = i+(a+1) by omega]
    omega

private def chunks (m : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => lookup (m%256) + chunks (m >>> 8) k

private theorem chunks_eq (m k : Nat) : chunks m k = count m.testBit 0 (8*k) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    have one : lookup (m%256) = count m.testBit 0 8 :=
      (byte_table ⟨m%256,Nat.mod_lt _ (by decide)⟩).trans (low_bits m 8)
    rw [chunks,one,ih,shift_window,Nat.add_zero]
    simpa only [show 8*(k+1) = 8+8*k by omega] using (join_count m.testBit 0 8 (8*k)).symm

def fastPopulation (m : Nat) : Nat := chunks m 11 + lookup ((m >>> 88)%4)

theorem fastPopulation_eq (m : Nat) : fastPopulation m = pop m := by
  have two : lookup ((m >>> 88)%4) = count (m >>> 88).testBit 0 2 :=
    (final_table ⟨(m >>> 88)%4,Nat.mod_lt _ (by decide)⟩).trans (low_bits (m >>> 88) 2)
  have counted (i n : Nat) : (List.range' i n).countP m.testBit = count m.testBit i n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => simp only [List.range'_succ,List.countP_cons,count,ih,Nat.add_comm]
  rw [fastPopulation,chunks_eq,two,shift_window,Nat.add_zero,pop,counted]
  exact (join_count m.testBit 0 88 2).symm

/-- Each row already carries its proof of the true capacity on the 90 sites. -/
inductive PhysicalTree where
  | conflict (i : Nat)
  | packing (ids : List Nat)
  | splitAt (i : Nat) (selected rejected : PhysicalTree)

private def fastCredit (rs : List Cell) (yes : Nat) :=
  (rs.map fun r => fastPopulation (r.bits &&& yes)).sum

private theorem fastCredit_eq (rs : List Cell) (yes : Nat) : fastCredit rs yes = credit rs yes := by
  simp only [fastCredit,credit,fastPopulation_eq]

def PhysicalTree.valid (t : PhysicalTree) (bank : Nat → Cell) (b yes no : Nat) : Bool :=
  match t with
  | .conflict i => decide ((bank i).cap < fastPopulation ((bank i).bits &&& yes))
  | .packing ids =>
    let rs := ids.map bank
    decide (fastPopulation yes + fastPopulation (outside rs yes no) + caps rs ≤ b + fastCredit rs yes)
  | .splitAt i on off =>
    on.valid bank b (yes ||| 2^i) no && off.valid bank b yes (no ||| 2^i)
termination_by structural t

theorem PhysicalTree.sound (bank : Nat → Cell) (b : Nat) (t : PhysicalTree) (yes no : Nat)
    (checked : t.valid bank b yes no = true) : Upper yes no b := by
  induction t generalizing yes no with
  | conflict i =>
    apply impossible (bank i)
    simpa only [PhysicalTree.valid,decide_eq_true_eq,fastPopulation_eq] using checked
  | packing ids =>
    apply leaf (ids.map bank)
    simpa only [PhysicalTree.valid,decide_eq_true_eq,fastPopulation_eq,fastCredit_eq] using checked
  | splitAt i on off left right =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp checked
    exact split (left _ _ l) (right _ _ r)

def checkedRecords (bank : Nat → Cell) (rows : List (Nat × PhysicalTree)) :=
  rows.all fun pair => pair.2.valid bank 40 (initial pair.1) (absent pair.1)

theorem checked_family {bank : Nat → Cell} {rows : List (Nat × PhysicalTree)}
    (verified : checkedRecords bank rows = true) {s : Nat → Bool} (free : Free s 90)
    (known : FourTermInterval.Extrema.mask s 0 45 ∈ rows.map Prod.fst) :
    count s 0 90 ≤ 40 := by
  obtain ⟨⟨m,t⟩,member,hm⟩ := List.mem_map.mp known
  exact prefix_case (t.sound bank 40 _ _ (List.all_eq_true.mp verified (m,t) member)) free hm.symm

def BoundFor (words : List Nat) : Prop :=
  ∀ {s : Nat → Bool}, Free s 90 → FourTermInterval.Extrema.mask s 0 45 ∈ words → count s 0 90 ≤ 40

theorem join_families {a b : List Nat} (x : BoundFor a) (y : BoundFor b) : BoundFor (a++b) := by
  intro s free member
  rcases List.mem_append.mp member with l | r
  · exact x free l
  · exact y free r

end Erdos142Interval90.UnitCover
