import W51WallControlledRows

/-! Treat the two possible successors of a white boundary as a pair.
When the next interior bit is black the second parent creates no new
row. When it is white, that parent contributes just one black row. -/
namespace W51.WallControlledPairs

open W51.ForcedPacked W51.WallControlledRows

structure Adjacent (lo hi : Nat) : Prop where
  white : lo.testBit 0=false
  black : hi.testBit 0=true
  tail : ∀ j, lo.testBit (j+1)=hi.testBit (j+1)

def nextWhite (x : Nat) := if x.testBit 1 then tick true x else tick false x
def nextBlack (x : Nat) := if x.testBit 1 then tick false x else tick true x

private theorem higher (b : Bool) (x j : Nat) :
    (tick b x).testBit (j+1)=xor (x.testBit (j+2)) (x.testBit (j+1) || x.testBit j) :=
  (physical (fun _ => b) x).2 0 j

theorem children (x : Nat) (white : x.testBit 0=false) : Adjacent (nextWhite x) (nextBlack x) := by
  constructor
  · unfold nextWhite
    cases h : x.testBit 1 with
    | false => change (tick false x).testBit 0=false; rw [edge,h,white] <;> rfl
    | true => change (tick true x).testBit 0=false; rw [edge,h,white] <;> rfl
  · unfold nextBlack
    cases h : x.testBit 1 with
    | false => change (tick true x).testBit 0=true; rw [edge,h,white] <;> rfl
    | true => change (tick false x).testBit 0=true; rw [edge,h,white] <;> rfl
  · intro j
    cases h : x.testBit 1 <;> simp [nextWhite,nextBlack,h,higher]

theorem children_cover (b : Bool) (x : Nat) : tick b x=nextWhite x ∨ tick b x=nextBlack x := by
  cases h : x.testBit 1 <;> cases b <;> simp [nextWhite,nextBlack,h]

theorem merges {lo hi : Nat} (adj : Adjacent lo hi) (bit : lo.testBit 1=true) :
    tick false hi=tick true lo := by
  apply Nat.eq_of_testBit_eq
  intro j
  have one : hi.testBit 1=true := (adj.tail 0).symm.trans bit
  cases j with
  | zero => rw [edge,edge,adj.black,adj.white,bit,one] <;> rfl
  | succ j =>
    rw [higher,higher,← adj.tail (j+1),← adj.tail j]
    cases j with
    | zero => rw [bit] <;> rfl
    | succ j => rw [adj.tail j]

theorem extra_black {lo hi : Nat} (adj : Adjacent lo hi) (bit : lo.testBit 1=false) :
    (tick false hi).testBit 0=true := by
  rw [edge,adj.black,← adj.tail 0,bit] <;> rfl

inductive Group where
  | white (x : Nat)
  | black (x : Nat)
  | pair (lo hi : Nat)

def singleton (x : Nat) := if x.testBit 0 then Group.black x else Group.white x

def Good : Group → Prop
  | .white x => x.testBit 0=false
  | .black x => x.testBit 0=true
  | .pair lo hi => Adjacent lo hi

def Member (z : Nat) : Group → Prop
  | .white x | .black x => z=x
  | .pair lo hi => z=lo ∨ z=hi

def groupRows : Group → List Nat
  | .white x | .black x => [x]
  | .pair lo hi => [lo,hi]

private theorem single_good (x : Nat) : Good (singleton x) := by
  cases h : x.testBit 0 <;> simp [singleton,h,Good]

private theorem single_mem (x : Nat) : Member x (singleton x) := by
  cases h : x.testBit 0 <;> simp [singleton,h,Member]

def expand : Group → List Group
  | .white x => [.pair (nextWhite x) (nextBlack x)]
  | .black x => [singleton (tick false x)]
  | .pair lo hi => if lo.testBit 1 then [.pair (nextWhite lo) (nextBlack lo)]
    else [.pair (nextWhite lo) (nextBlack lo),.black (tick false hi)]

theorem step_cover (g : Group) (good : Good g) (b : Bool) (x : Nat) (mem : Member x g) :
    ∃ h ∈ expand g, Good h ∧ Member (tick b x) h := by
  cases g with
  | white z =>
    change x=z at mem
    subst x
    exact ⟨.pair (nextWhite z) (nextBlack z),List.mem_cons_self,children z good,children_cover b z⟩
  | black z =>
    change x=z at mem
    subst x
    have eq : tick b z=tick false z := by cases b with
      | false => rfl
      | true => exact blocked z good
    exact ⟨singleton (tick false z),List.mem_cons_self,single_good _,by rw [eq]; exact single_mem _⟩
  | pair lo hi =>
    change Adjacent lo hi at good
    cases bit : lo.testBit 1 with
    | true =>
      have base : tick b x=nextWhite lo ∨ tick b x=nextBlack lo := by
        rcases mem with eq | eq
        · rw [eq]; exact children_cover b lo
        · rw [eq]
          have same : tick b hi=tick false hi := by cases b with
            | false => rfl
            | true => exact blocked hi good.black
          rw [same,merges good bit]
          exact children_cover true lo
      exact ⟨.pair (nextWhite lo) (nextBlack lo),by simp [expand,bit],children lo good.white,base⟩
    | false =>
      rcases mem with eq | eq
      · subst x
        exact ⟨.pair (nextWhite lo) (nextBlack lo),by simp [expand,bit],children lo good.white,children_cover b lo⟩
      · subst x
        have same : tick b hi=tick false hi := by cases b with
          | false => rfl
          | true => exact blocked hi good.black
        exact ⟨.black (tick false hi),by simp [expand,bit],extra_black good bit,same⟩

def cover : Nat → Group → List Nat
  | 0,g => groupRows g
  | n+1,g => (expand g).flatMap (cover n)

theorem complete (w : Nat → Bool) (x k : Nat) (g : Group) (good : Good g) (mem : Member x g) :
    rows w x k∈cover k g := by
  induction k generalizing w x g with
  | zero => cases g <;> simp_all [cover,groupRows,Member,rows]
  | succ k ih =>
    obtain ⟨h,inside,valid,contains⟩ := step_cover g good (w 0) x mem
    rw [shift,cover,List.mem_flatMap]
    exact ⟨h,inside,ih _ _ _ valid contains⟩

structure Capacity where
  white : Nat
  black : Nat
  pair : Nat

def caps : Nat → Capacity
  | 0 => ⟨1,1,2⟩
  | n+1 => ⟨(caps n).pair,(caps n).white,(caps n).pair+(caps n).black⟩

private theorem ordered (n : Nat) : (caps n).black≤(caps n).white ∧ (caps n).white≤(caps n).pair := by
  induction n with
  | zero => decide
  | succ n ih =>
    change (caps n).white≤(caps n).pair ∧ (caps n).pair≤(caps n).pair+(caps n).black
    exact ⟨ih.2,by omega⟩

def cost (c : Capacity) : Group → Nat
  | .white _ => c.white
  | .black _ => c.black
  | .pair _ _ => c.pair

theorem bound (n : Nat) (g : Group) : (cover n g).length≤cost (caps n) g := by
  induction n generalizing g with
  | zero => cases g <;> exact Nat.le_refl _
  | succ n ih =>
    cases g with
    | white x => simpa [cover,expand,caps,cost] using ih (.pair (nextWhite x) (nextBlack x))
    | black x =>
      have v := ih (singleton (tick false x))
      have le := (ordered n).1
      cases h : (tick false x).testBit 0 <;> simp [cover,expand,singleton,h,caps,cost] at v ⊢ <;> omega
    | pair lo hi =>
      have p := ih (.pair (nextWhite lo) (nextBlack lo))
      have b := ih (.black (tick false hi))
      change _≤(caps n).pair at p
      change _≤(caps n).black at b
      cases bit : lo.testBit 1 <;> simp [cover,expand,bit,caps,cost] <;> omega

theorem from_white (w : Nat → Bool) (k : Nat) :
    rows w 0 k∈cover k (.white 0) ∧ (cover k (.white 0)).length≤(caps k).white :=
  ⟨complete w 0 k (.white 0) rfl rfl,bound k (.white 0)⟩

theorem recurrence (n : Nat) : (caps (n+3)).white=(caps (n+2)).white+(caps n).white := rfl

#print axioms children
#print axioms merges
#print axioms step_cover
#print axioms complete
#print axioms bound
#print axioms from_white
#print axioms recurrence
end W51.WallControlledPairs
