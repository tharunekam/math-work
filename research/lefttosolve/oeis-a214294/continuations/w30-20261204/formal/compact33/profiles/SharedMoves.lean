import SparseMoves

/-! Universal exact-charge checks with physical subgoals shared at every row. -/
namespace CapDP.SharedMoves
open CapDP.RowMachine CapDP.SymbolicImage CapDP.WeightedImage CapDP.SparseMoves

structure Task where
  src : Nat
  dst : Nat
  carry : Index
  rem : Nat
  deriving DecidableEq

/-- Used only to sort. Coalescing always compares the entire task. -/
def orderCode (t : Task) : Nat := ((t.src*16384+t.dst)*9+t.carry.val)*3+t.rem

def compress : List Task → List Task
  | [] => []
  | a::as => if as.head?=some a then compress as else a::compress as

theorem compress_mem (t : Task) (xs : List Task) : t∈compress xs ↔ t∈xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    by_cases head : as.head?=some a
    · have inside : a∈as := by cases as <;> simp_all
      rw [compress,if_pos head,ih,List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl|member)
        · exact inside
        · exact member
    · rw [compress,if_neg head,List.mem_cons,List.mem_cons,ih]

/-- Structural radix partition on the low 34 ordering bits. Equality in
the last bucket is tested on complete records, including for larger IDs. -/
def radix : Nat → List Task → List Task
  | 0, xs => compress xs
  | k+1, a::b::rest =>
    let xs := a::b::rest
    radix k (xs.filter (fun t => !(orderCode t).testBit k)) ++
      radix k (xs.filter (fun t => (orderCode t).testBit k))
  | _+1, xs => xs

theorem radix_mem (n : Nat) (t : Task) (xs : List Task) : t∈radix n xs ↔ t∈xs := by
  induction n generalizing xs with
  | zero => exact compress_mem t xs
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons a xs =>
      cases xs with
      | nil => rfl
      | cons b rest =>
        change t∈(radix n _ ++ radix n _) ↔ _
        rw [List.mem_append,ih,ih,List.mem_filter,List.mem_filter]
        cases flag : (orderCode t).testBit n <;> simp

def unique (tasks : List Task) : List Task := radix 34 tasks

theorem unique_mem (t : Task) (xs : List Task) : t∈unique xs ↔ t∈xs := radix_mem 34 t xs

def digitTasks (child : Children) (f : Bool) (t : Task) (d : PairDigit) : List Task :=
  let a := child t.src d
  if a=0 then [] else
    ((choices f t.carry d).filter (fun m => decide (m.fee≤t.rem))).map fun m =>
      ⟨a,child t.dst m.out,m.next,t.rem-m.fee⟩

def successors (child : Children) (f : Bool) (t : Task) : List Task :=
  if t.src=0 then [] else (List.finRange 4).flatMap (digitTasks child f t)

def layer (child : Children) (f : Bool) (tasks : List Task) : List Task :=
  unique (tasks.flatMap (successors child f))

theorem layer_contains (child : Children) (r : RowSpec) (tasks : List Task) (t : Task)
    (inList : t∈tasks) (live : t.src≠0) (d : PairDigit) (g : Digit) (q : S)
    (allow : Allowed r d g) (phys : q∈nfaStep (r.flush,g) (raw t.carry))
    (childLive : child t.src d≠0) (enough : charge r d g≤t.rem) :
    ∃ k : Index, raw k=q ∧
      (⟨child t.src d,child t.dst (destDigit d g),k,t.rem-charge r d g⟩ : Task) ∈ layer child r.flush tasks := by
  have free : Allowed ⟨r.flush,none⟩ d g := ⟨allow.1,allow.2.1,Or.inl rfl⟩
  obtain ⟨m,member,out,next,fee⟩ := covers r.flush t.carry d g free q phys
  change m.fee=charge r d g at fee
  refine ⟨m.next,next,(unique_mem ..).mpr (List.mem_flatMap.mpr ⟨t,inList,?_⟩)⟩
  rw [successors,if_neg live]
  apply List.mem_flatMap.mpr
  refine ⟨d,List.mem_finRange d,?_⟩
  rw [digitTasks,if_neg childLive]
  apply List.mem_map.mpr
  refine ⟨m,List.mem_filter.mpr ⟨member,decide_eq_true (by simpa only [fee] using enough)⟩,?_⟩
  rw [out,fee]

def accepted (t : Task) : Bool := decide (t.src≠1 ∨ raw t.carry≠0 ∨ t.rem≠0 ∨ t.dst=1)

def check (child : Children) : List RowSpec → List Task → Bool
  | [], tasks => tasks.all accepted
  | r::rs, tasks => check child rs (layer child r.flush tasks)

theorem path (child : Children) (dead : ∀ i, child 0 i=0)
    {rs : List RowSpec} {q : S} {ins outs : List PairDigit} {gs : List Digit}
    (trajectory : ImagePath rs q ins gs outs) {t : Task} {tasks : List Task}
    (state : raw t.carry=q) (pass : check child rs tasks=true) (present : t∈tasks)
    (budget : t.rem=cost rs ins gs) (input : Reads child t.src ins) : Reads child t.dst outs := by
  induction trajectory generalizing t tasks with
  | done =>
    have ok := List.all_eq_true.mp pass t present
    change decide (t.src≠1 ∨ raw t.carry≠0 ∨ t.rem≠0 ∨ t.dst=1)=true at ok
    rcases of_decide_eq_true ok with h|h|h|h
    · exact (h input).elim
    · exact (h state).elim
    · exact (h budget).elim
    · exact h
  | @step r rs q v d g is ds os allow physical rest ih =>
    by_cases bad : t.src=0
    · rw [bad] at input
      exact (dead_rejects child dead _ input).elim
    by_cases empty : child t.src d=0
    · change Reads child (child t.src d) is at input
      rw [empty] at input
      exact (dead_rejects child dead _ input).elim
    have step : v∈nfaStep (r.flush,g) (raw t.carry) := by rwa [state]
    change t.rem=charge r d g+cost rs is ds at budget
    obtain ⟨k,next,mem⟩ := layer_contains child r tasks t present bad d g v allow step empty (by omega)
    apply ih (t:=⟨child t.src d,child t.dst (destDigit d g),k,t.rem-charge r d g⟩) next pass mem
    · change t.rem-charge r d g=cost rs is ds
      omega
    · exact input

end CapDP.SharedMoves
