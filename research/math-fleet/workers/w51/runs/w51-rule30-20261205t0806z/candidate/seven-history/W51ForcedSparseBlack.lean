import W51ForcedSparseSeed
import W51ForcedRunClock

/-! The optimal constant-black witness time for at most r initially
black western cells depends only on their number, even when their
positions are arbitrarily far apart. -/
namespace W51.ForcedSparseBlack

open W51.ForcedHalf W51.ForcedSparseSeed

private theorem floor_member (xs : List Nat) (low x : Nat) (ord : Ordered low xs) (mem : x∈xs) : low≤x := by
  induction xs generalizing low with
  | nil => cases mem
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with eq | later
    · rw [eq]; exact ord.1
    · exact Nat.le_trans ord.1 (Nat.le_trans (by omega : y≤y+1) (ih (y+1) ord.2 later))

private theorem missing (xs : List Nat) (low a : Nat) (ord : Ordered low xs) :
    ∃ i, i≤xs.length ∧ a+2*i∉xs := by
  induction xs generalizing low a with
  | nil => exact ⟨0,Nat.le_refl _,by simp⟩
  | cons x xs ih =>
    by_cases same : x=a
    · obtain ⟨i,small,no⟩ := ih (x+1) (a+2) ord.2
      refine ⟨i+1,by simpa only [List.length_cons,Nat.succ_le_succ_iff] using small,?_⟩
      intro yes
      rcases List.mem_cons.mp yes with here | later
      · omega
      · exact no (by rwa [show a+2*(i+1)=a+2+2*i by omega] at later)
    · by_cases before : x<a
      · obtain ⟨i,small,no⟩ := ih (x+1) a ord.2
        refine ⟨i,by rw [List.length_cons]; omega,?_⟩
        intro yes
        rcases List.mem_cons.mp yes with here | later
        · omega
        · exact no later
      · refine ⟨0,Nat.zero_le _,?_⟩
        change a+0∉x::xs
        rw [Nat.add_zero]
        intro mem
        rcases List.mem_cons.mp mem with eq | later
        · exact same eq.symm
        · have large := floor_member xs (x+1) a ord.2 later
          omega

private theorem even_bit (i : Nat) : alternating (2*i)=false := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (!(!(alternating (2*i))))=false
    rw [ih]

private theorem odd_bit (i : Nat) : alternating (2*i+1)=true := by
  change (!(alternating (2*i)))=true
  rw [even_bit]

theorem black_bound (r : Nat) (xs : List Nat) (ord : Ordered 0 xs) (small : xs.length≤r)
    (X : Nat → Nat → Bool) (ex : Evolves (fun _ => true) X)
    (support : ∀ j, X 0 j=true → j∈xs) : ∃ t, t≤2*r+1 ∧ X t 0=true := by
  obtain ⟨i,bound,absent⟩ := missing xs 0 1 ord
  have absent' : 2*i+1∉xs := by simpa only [Nat.add_comm 1 (2*i)] using absent
  have diff : X 0 (2*i+1)≠alternating (2*i+1) := by
    intro eq
    exact absent' (support _ (eq.trans (odd_bit i)))
  obtain ⟨t,early,first⟩ := first_of_mismatch (X 0) alternating (2*i+1) diff
  exact ⟨t,by omega,(constant_black_exact X ex t first).2⟩

/-- A black input stretch one tick beyond the deadline gives a
canonical R2 witness for the actual forced process. The current
western row may have its occupied cells at arbitrary positions. -/
theorem long_run (w : Nat → Bool) (seed A r : Nat) (xs : List Nat)
    (ord : Ordered 0 xs) (small : xs.length≤r)
    (on : ∀ i, i≤2*r+2 → w (A+i)=true)
    (support : ∀ j, (W51.ForcedPacked.rows w seed A).testBit j=true → j∈xs) :
    ∃ t, t≤2*r+1 ∧ W51.ForcedRunClock.Hit w seed (A+t) := by
  let n := W51.ForcedPacked.rows w seed A
  obtain ⟨t,early,seen⟩ := black_bound r xs ord small
    (W51.ForcedPacked.cells (fun _ => true) n) (W51.ForcedPacked.physical _ n) support
  have matchRows := W51.ForcedRunClock.follows_black w seed A t (fun i hi => on i (by omega))
  have reading : W51.ForcedPacked.cells w seed (A+t) 0=true := by
    change (W51.ForcedPacked.rows w seed (A+t)).testBit 0=true
    rw [matchRows]
    exact seen
  refine ⟨t,early,on t (by omega),?_⟩
  rw [reading,show A+t+1=A+(t+1) by omega,on (t+1) (by omega)]

/-- Truncating the alternating row after r black cells realizes the
bound. Its full initial black support is exactly {1,3,...,2r-1}. -/
theorem sharp (r : Nat) : ∃ X, Evolves (fun _ => true) X ∧
    (∀ j, X 0 j=true ↔ ∃ i, i<r ∧ j=2*i+1) ∧
    (∀ t, t<2*r+1 → X t 0=false) ∧ X (2*r+1) 0=true := by
  let u := fun j : Nat => if j<2*r then alternating j else false
  let X := simulate (fun _ => true) u
  have ex := simulate_evolves (fun _ => true) u
  have first : First (X 0) alternating (2*r+1) := by
    constructor
    · intro j early
      change (if j<2*r then alternating j else false)=alternating j
      by_cases low : j<2*r
      · exact if_pos low
      · rw [if_neg low,show j=2*r by omega,even_bit]
    · change (if 2*r+1<2*r then alternating (2*r+1) else false)≠alternating (2*r+1)
      rw [if_neg (by omega),odd_bit]
      decide
  refine ⟨X,ex,?_,constant_black_exact X ex _ first⟩
  intro j
  change (if j<2*r then alternating j else false)=true ↔ _
  constructor
  · intro isBlack
    have low : j<2*r := by
      by_cases fit : j<2*r
      · exact fit
      · rw [if_neg fit] at isBlack
        contradiction
    rw [if_pos low] at isBlack
    let i := j/2
    have split : 2*i+j%2=j := Nat.div_add_mod j 2
    have rem := Nat.mod_lt j (by decide : 0<2)
    have odd : j%2=1 := by
      by_cases odd : j%2=1
      · exact odd
      · rw [show j=2*i by omega,even_bit] at isBlack
        contradiction
    exact ⟨i,by omega,by omega⟩
  · rintro ⟨i,small,rfl⟩
    rw [if_pos (by omega),odd_bit]

/-- The unique support list attaining the worst deadline. -/
def progression : Nat → Nat → List Nat
  | 0,_ => []
  | r+1,a => a::progression r (a+2)

private theorem member_index (r a x : Nat) (inside : x∈progression r a) :
    ∃ i, i<r ∧ x=a+2*i := by
  induction r generalizing a with
  | zero => cases inside
  | succ r ih =>
    rcases List.mem_cons.mp inside with eq | later
    · exact ⟨0,by omega,by omega⟩
    · obtain ⟨i,small,same⟩ := ih (a+2) later
      exact ⟨i+1,by omega,by omega⟩

private theorem saturated (r : Nat) (xs : List Nat) (low a : Nat)
    (ord : Ordered low xs) (size : xs.length≤r)
    (containsAll : ∀ i, i<r → a+2*i∈xs) : xs=progression r a := by
  induction r generalizing xs low a with
  | zero =>
    cases xs with
    | nil => rfl
    | cons x xs => simp at size
  | succ r ih =>
    cases xs with
    | nil =>
      have impossible := containsAll 0 (by omega)
      cases impossible
    | cons x xs =>
      have tailBound : xs.length≤r := by simpa only [List.length_cons,Nat.succ_le_succ_iff] using size
      have left : x≤a := by
        have zero : a∈x::xs := by simpa only [Nat.mul_zero,Nat.add_zero] using containsAll 0 (by omega)
        rcases List.mem_cons.mp zero with eq | later
        · omega
        · have bound := floor_member xs (x+1) a ord.2 later
          omega
      have head : x=a := by
        by_cases equal : x=a
        · exact equal
        · obtain ⟨i,short,absent⟩ := missing xs (x+1) a ord.2
          have member := containsAll i (by omega)
          rcases List.mem_cons.mp member with here | later
          · omega
          · exact False.elim (absent later)
      subst x
      have rest (i : Nat) (short : i<r) : a+2+2*i∈xs := by
        have member := containsAll (i+1) (by omega)
        rcases List.mem_cons.mp member with here | later
        · omega
        · rwa [show a+2*(i+1)=a+2+2*i by omega] at later
      rw [progression,ih xs (a+1) (a+2) ord.2 tailBound rest]

theorem unique_worst (r : Nat) (xs : List Nat) (ord : Ordered 0 xs) (size : xs.length≤r)
    (X : Nat → Nat → Bool) (ev : Evolves (fun _ => true) X) (support : ∀ j, X 0 j=true → j∈xs)
    (delay : ∀ t, t<2*r → X t 0=false) :
    xs=progression r 1 ∧ ∀ j, X 0 j=true ↔ ∃ i, i<r ∧ j=2*i+1 := by
  have marked (i : Nat) (small : i<r) : X 0 (2*i+1)=true := by
    apply Classical.byContradiction
    intro no
    have diff : X 0 (2*i+1)≠alternating (2*i+1) := by rwa [odd_bit]
    obtain ⟨t,le,first⟩ := first_of_mismatch (X 0) alternating (2*i+1) diff
    have yes := (constant_black_exact X ev t first).2
    rw [delay t (by omega)] at yes
    contradiction
  have list := saturated r xs 0 1 ord size (by
    intro i small
    rw [Nat.add_comm 1 (2*i)]
    exact support _ (marked i small))
  refine ⟨list,?_⟩
  intro j
  constructor
  · intro active
    have present := support j active
    rw [list] at present
    obtain ⟨i,small,eq⟩ := member_index r 1 j present
    exact ⟨i,small,by omega⟩
  · rintro ⟨i,small,rfl⟩
    exact marked i small


/-- If no witness occurs before time 2r, the unique extremal support is
already forced and the first witness occurs at 2r+1. In particular
time 2r is impossible for a first witness. -/
theorem last_two (r : Nat) (xs : List Nat) (ord : Ordered 0 xs) (size : xs.length≤r)
    (X : Nat → Nat → Bool) (ev : Evolves (fun _ => true) X) (support : ∀ j, X 0 j=true → j∈xs)
    (delay : ∀ t, t<2*r → X t 0=false) :
    (∀ t, t<2*r+1 → X t 0=false) ∧ X (2*r+1) 0=true := by
  have bits := (unique_worst r xs ord size X ev support delay).2
  apply constant_black_exact X ev
  constructor
  · intro j hj
    let i := j/2
    have split : 2*i+j%2=j := Nat.div_add_mod j 2
    have rem := Nat.mod_lt j (by decide : 0<2)
    by_cases odd : j%2=1
    · have eq : j=2*i+1 := by omega
      exact ((bits j).mpr ⟨i,by omega,eq⟩).trans (by rw [eq,odd_bit])
    · have eq : j=2*i := by omega
      rw [eq,even_bit]
      cases h : X 0 (2*i) with
      | false => rfl
      | true =>
        obtain ⟨k,_,bad⟩ := (bits _).mp h
        omega
  · rw [odd_bit]
    intro black
    obtain ⟨k,lt,bad⟩ := (bits _).mp black
    omega

#print axioms unique_worst
#print axioms last_two
#print axioms black_bound
#print axioms long_run
#print axioms sharp
end W51.ForcedSparseBlack
