import SeventeenPotential
import SectorSearch
namespace PentominoSeventeen.Program

open PentominoSector18.Search

def branches (f : Nat → Nat → Bool) : List Nat → List Nat → Bool
  | [], [] => true
  | m :: ms, i :: is => f i m && branches f ms is
  | _, _ => false

theorem listed_child {f : Nat → Nat → Bool} {moves indices : List Nat} {q : Nat}
    (ok : branches f moves indices = true) (member : q ∈ moves) : ∃ k, f k q = true := by
  induction moves generalizing indices with
  | nil => cases member
  | cons a rest ih =>
    cases indices with
    | nil => cases ok
    | cons k ks =>
      have valid := Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp member with eq | tail
      · subst q
        exact ⟨k,valid.1⟩
      · exact ih valid.2 tail

/-- A label of 511 checks the terminal predicate. Every other label has to pivot
on a required uncovered bit and supply one certificate child per possible move. -/
def check (required : Nat) (ways : Nat → List Nat) (program : Nat → Nat × List Nat)
    (accept : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel+1, index, used =>
    let (pivot,indices) := program index
    if pivot = 511 then ((required &&& used) == required) && accept used
    else if required.testBit pivot && !(used.testBit pivot) then
      branches (fun child move => check required ways program accept fuel child (used ||| move))
        ((ways pivot).filter fun move => (move &&& used) == 0) indices
    else false

theorem check_sound (required : Nat) (ways : Nat → List Nat) (program : Nat → Nat × List Nat)
    (accept : Nat → Bool) (selected : Nat → Prop) (full : Nat)
    (footprint : ∀ j, full.testBit j = true ↔ ∃ q, selected q ∧ q.testBit j = true)
    (covers : ∀ p, required.testBit p = true →
      ∃ q ∈ ways p, selected q ∧ q.testBit p = true)
    (touches : ∀ q, selected q → ∃ j, required.testBit j = true ∧ q.testBit j = true)
    (separate : ∀ a b, selected a → selected b → a ≠ b →
      ∀ j, a.testBit j = true → b.testBit j = false) :
    ∀ fuel index used, Consistent selected used → Submask used full →
      check required ways program accept fuel index used = true → accept full = true := by
  intro fuel
  induction fuel with
  | zero => intro index used _ _ checked; cases checked
  | succ fuel ih =>
    intro index used valid included checked
    obtain ⟨pivot,indices,hp⟩ : ∃ p c, program index = (p,c) := by
      exact ⟨(program index).1,(program index).2,rfl⟩
    simp only [check,hp] at checked
    split at checked
    · have leaf := Bool.and_eq_true_iff.mp checked
      have same := exact_footprint valid included footprint touches (beq_iff_eq.mp leaf.1)
      exact same ▸ leaf.2
    · split at checked
      · rename_i test
        have t := Bool.and_eq_true_iff.mp test
        have vacant : used.testBit pivot = false := by simpa using t.2
        obtain ⟨q,legal,choice,hit⟩ := covers pivot t.1
        have fresh : ∀ j, q.testBit j = true → used.testBit j = false := by
          rcases valid q choice with clear | occupied
          · exact clear
          · have collision := occupied pivot hit
            simp [vacant] at collision
        have allowed : q ∈ (ways pivot).filter (fun m => (m &&& used) == 0) :=
          List.mem_filter.mpr ⟨legal,by simp [no_overlap fresh]⟩
        obtain ⟨child,next⟩ := listed_child checked allowed
        apply ih child (used ||| q) (consistent_add valid choice separate) _ next
        intro j hj
        rw [Nat.testBit_or] at hj
        cases bit : used.testBit j with
        | true => exact included j bit
        | false =>
          have now : q.testBit j = true := by simpa [bit] using hj
          exact (footprint j).2 ⟨q,choice,now⟩
      · cases checked

theorem at_root (required : Nat) (ways : Nat → List Nat) (program : Nat → Nat × List Nat)
    (accept : Nat → Bool) (selected : Nat → Prop) (full fuel root : Nat)
    (footprint : ∀ j, full.testBit j = true ↔ ∃ q, selected q ∧ q.testBit j = true)
    (covers : ∀ p, required.testBit p = true → ∃ q ∈ ways p, selected q ∧ q.testBit p = true)
    (touches : ∀ q, selected q → ∃ j, required.testBit j = true ∧ q.testBit j = true)
    (separate : ∀ a b, selected a → selected b → a ≠ b →
      ∀ j, a.testBit j = true → b.testBit j = false)
    (certificate : check required ways program accept fuel root 0 = true) : accept full = true := by
  apply check_sound required ways program accept selected full footprint covers touches separate
    fuel root 0 _ _ certificate
  · intro q _
    left
    simp
  · intro j h
    simp at h

end PentominoSeventeen.Program

namespace PentominoSeventeen.Automatic

open Box

def choices (ways : Nat → List Nat) (used p : Nat) :=
  (ways p).filter (fun q => (q &&& used) == 0)

def countUpTo (used : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | _ :: _, 0 => 0
  | move :: rest, limit+1 =>
    if (move &&& used) == 0 then 1 + countUpTo used rest limit
    else countUpTo used rest (limit+1)

def firstVacant (used : Nat) : List Nat → Nat → List Nat
  | [], _ => []
  | _, 0 => []
  | p::rest, count+1 => if used.testBit p then firstVacant used rest (count+1)
    else p::firstVacant used rest count

def choose (ways : Nat → List Nat) (used : Nat) : List Nat → Nat → Nat → Nat
  | [], best, _ => best
  | p::ps, best, count =>
    let k := countUpTo used (ways p) count
    if k≤1 then p else if k<count then choose ways used ps p k else choose ways used ps best count

def pivot (points : List Nat) (ways : Nat → List Nat) (used : Nat) :=
  choose ways used (firstVacant used points 4) 511 100000

def program (points : List Nat) (ways : Nat → List Nat) (used : Nat) :=
  let p := pivot points ways used
  (p,(choices ways used p).map (fun q => used ||| q))

theorem branches_map (f : Nat → Nat → Bool) (g : Nat → Nat) (xs : List Nat) :
    Program.branches f xs (xs.map g) = xs.all (fun x => f (g x) x) := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [Program.branches,ih]

def run (required : Nat) (points : List Nat) (ways : Nat → List Nat) (accept : Nat → Bool) :
    Nat → Nat → Bool
  | 0, _ => false
  | fuel+1, used =>
    let p := pivot points ways used
    if p = 511 then ((required &&& used) == required) && accept used
    else if required.testBit p && !(used.testBit p) then
      (choices ways used p).all (fun q => run required points ways accept fuel (used ||| q))
    else false

theorem run_eq (required : Nat) (points : List Nat) (ways : Nat → List Nat) (accept : Nat → Bool)
    (fuel used : Nat) : run required points ways accept fuel used =
      Program.check required ways (program points ways) accept fuel used used := by
  induction fuel generalizing used with
  | zero => rfl
  | succ fuel ih =>
    simp only [run,Program.check,program,choices,branches_map,← ih]

theorem sound (required : Nat) (points : List Nat) (ways : Nat → List Nat) (accept : Nat → Bool)
    (selected : Nat → Prop) (full fuel : Nat)
    (footprint : ∀ j, full.testBit j = true ↔ ∃ q, selected q ∧ q.testBit j = true)
    (covers : ∀ p, required.testBit p = true → ∃ q ∈ ways p, selected q ∧ q.testBit p = true)
    (touches : ∀ q, selected q → ∃ j, required.testBit j = true ∧ q.testBit j = true)
    (separate : ∀ a b, selected a → selected b → a ≠ b →
      ∀ j, a.testBit j = true → b.testBit j = false)
    (cert : run required points ways accept fuel 0 = true) : accept full = true := by
  rw [run_eq] at cert
  exact Program.at_root required ways _ accept selected full fuel 0 footprint covers touches separate cert

def table (a b k : Nat) :=
  (Array.range (size a b k)).map fun p =>
    if (required a b k).testBit p then (moves a b k).filter (fun m => m.testBit p) else []

def ways (a b k p : Nat) := ((table a b k)[p]?).getD []

def points (a b k : Nat) :=
  ((List.range (a+b-1)).flatMap fun d => ((List.range a).filter (fun x => x≤d ∧ d-x<b)).map
    (fun x=>(b+2)*x+(d-x))) ++ (List.range (k+(optional a b).length)).map (fun j=>area a b+j)

def verdict (side a b k full : Nat) :=
  condition side k (horizontal a b full) (vertical a b full)

def verify (side a b k : Nat) :=
  run (required a b k) (points a b k) (ways a b k) (verdict side a b k) 45 0

theorem ways_member {a b k p q : Nat} (bound : p<size a b k)
    (needed : (required a b k).testBit p=true) (member : q∈moves a b k) (hit : q.testBit p=true) :
    q∈ways a b k p := by
  simp [ways,table,bound,needed,member,hit]

end PentominoSeventeen.Automatic
#print axioms PentominoSeventeen.Automatic.sound
