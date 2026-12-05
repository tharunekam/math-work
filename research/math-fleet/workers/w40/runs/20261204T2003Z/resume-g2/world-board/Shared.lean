import PCheck

namespace W40SharedWorlds
open W40PackedBoard

structure Region where
  tree : Tree
  units : List Lit

def holds (v : Nat → Bool) (c : Region) := ∀ l ∈ c.units, v l.1 = l.2

def size : List Region → Nat
  | [] => 0
  | c::cs => c.tree.count + size cs

def Fits (v : Nat → Bool) (c : Region) (start row : Nat) :=
  row < start ∨ start+c.tree.count ≤ row ∨ (row=start+c.tree.row v ∧ holds v c)

def AllFit (v : Nat → Bool) (row : Nat) : Nat → List Region → Prop
  | _,[] => True
  | start,c::cs => Fits v c start row ∧ AllFit v row (start+c.tree.count) cs

private theorem before (v : Nat → Bool) (cs : List Region) {row start : Nat} (h : row < start) :
    AllFit v row start cs := by
  induction cs generalizing start with
  | nil => trivial
  | cons c cs ih => exact ⟨Or.inl h,ih (by omega)⟩

private theorem after (v : Nat → Bool) (cs : List Region) {row start : Nat} (h : start+size cs ≤ row) :
    AllFit v row start cs := by
  induction cs generalizing start with
  | nil => trivial
  | cons c cs ih =>
    simp only [size] at h
    exact ⟨Or.inr (Or.inl (by omega)),ih (by omega)⟩

theorem select_world {v : Nat → Bool} {c : Region} (cs : List Region) (hc : c ∈ cs)
    (ok : holds v c) (start : Nat) :
    ∃ row, start ≤ row ∧ row < start+size cs ∧ AllFit v row start cs := by
  induction cs generalizing start with
  | nil => cases hc
  | cons d ds ih =>
    rcases List.mem_cons.mp hc with rfl | contained
    · have bound := c.tree.row_lt v
      refine ⟨start+c.tree.row v, by omega, by simp only [size]; omega, ?_⟩
      exact ⟨Or.inr (Or.inr ⟨rfl,ok⟩),before v ds (by omega)⟩
    · obtain ⟨row,lo,hi,fit⟩ := ih contained (start+d.tree.count)
      exact ⟨row,by omega,by simp only [size]; omega,Or.inr (Or.inl lo),fit⟩

def addUnits (bits : Nat) : List Lit → Board → Board
  | [],b => b
  | l::ls,b => addUnits bits ls (put b l bits)

theorem units_good (ls : List Lit) {v : Nat → Bool} {row bits : Nat} {b : Board}
    (good : Good v row b) (legal : ∀ l ∈ ls, bits.testBit row = true → v l.1 = l.2) :
    Good v row (addUnits bits ls b) := by
  induction ls generalizing b with
  | nil => exact good
  | cons l ls ih =>
    apply ih (put_good good (legal l (List.mem_cons_self ..)))
    exact fun k hk => legal k (List.mem_cons_of_mem _ hk)

def populate : List Region → Nat → Board → Board
  | [],_,b => b
  | c::cs,base,b =>
    let initial := c.tree.fill base b
    populate cs (base+c.tree.count) (addUnits (interval base c.tree.count) c.units initial)

theorem populate_good (cs : List Region) (v : Nat → Bool) (row base : Nat) (b : Board)
    (hg : Good v row b) (legal : AllFit v row base cs) : Good v row (populate cs base b) := by
  induction cs generalizing base b with
  | nil => exact hg
  | cons c cs ih =>
    obtain ⟨head,tail⟩ := legal
    have treeOK : Allowed v c.tree base row := by
      rcases head with h|h|⟨hw,_⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr hw)
    apply ih _ _ _ tail
    apply units_good _ (c.tree.fill_good v base row b hg treeOK)
    intro l hl included
    obtain ⟨lo,hi⟩ := interval_bit.mp included
    rcases head with h|h|⟨_,hh⟩
    · omega
    · omega
    · exact hh l hl

def check (cs : List Region) (rows : List (List Lit)) (nvars rounds : Nat) : Bool :=
  let width := size cs
  let mask := 2^width-1
  let b := run rows mask rounds (populate cs 0 ⟨width,0⟩)
  (conflicts b nvars &&& mask) == mask

theorem impossible (cs : List Region) (rows : List (List Lit)) (nvars rounds : Nat)
    (ok : check cs rows nvars rounds = true) {v : Nat → Bool} (modeled : ∀ c ∈ rows, modelsClause v c)
    (region : Region) (mem : region ∈ cs) (assign : holds v region) : False := by
  obtain ⟨r,_,hi,legal⟩ := select_world cs mem assign 0
  let mask := 2^(size cs)-1
  let b := run rows mask rounds (populate cs 0 ⟨size cs,0⟩)
  have empty : Good v r ⟨size cs,0⟩ := by
    intro l bit
    simp [col] at bit
  have good : Good v r b := run_good rows rounds _ (populate_good cs v r 0 _ empty legal) modeled
  have hit : mask.testBit r = true := by simpa [mask] using hi
  have eq : (conflicts b nvars &&& mask) = mask := by simpa only [check,b,mask,beq_iff_eq] using ok
  have bit := congrArg (fun x : Nat => x.testBit r) eq
  simp [Nat.testBit_and,conflicts_clear good nvars,hit] at bit

end W40SharedWorlds
#print axioms W40SharedWorlds.impossible
