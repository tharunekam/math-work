import W51WallPeriodicDualRealization

/-! A finite list of temporal profiles enumerates exactly the full
Rule 30 configurations fixed by a positive number of ticks. Iteration
takes place on lists of length p, keeping the finite checker separate
from the infinite spacetime semantics. -/
namespace W51.PeriodicCatalogue

open W51.PeriodicDual W51.PeriodicDualCount W51.PeriodicDualRealization
open W51.WallPeriodicGap W51.WallPeriodicSpatial

def stream (p : Nat) (v : List Nat) (t : Nat) := v.getD (t%p) 0
def next (p : Nat) (v : List Nat) := window (move (stream p v)) 0 p
def seek (p : Nat) (target : List Nat) : Nat → List Nat → Bool
  | 0,_ => false
  | n+1,v => let u := next p v; (u == target) || seek p target n u
def returns (p : Nat) (v : List Nat) := seek p v (fib (2*p+2)) v
def catalogue (p : Nat) := (words p false).filter (returns p)

private theorem advance {α : Type} (f : α → α) (n : Nat) (x : α) :
    applyN f n (f x)=applyN f (n+1) x := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

private theorem seek_spec (p : Nat) (target : List Nat) (n : Nat) (v : List Nat) :
    seek p target n v=true ↔ ∃ i, i<n ∧ applyN (next p) (i+1) v=target := by
  induction n generalizing v with
  | zero =>
    constructor
    · intro h; exact Bool.noConfusion h
    · rintro ⟨i,hi,_⟩; omega
  | succ n ih =>
    rw [seek,Bool.or_eq_true_iff,beq_iff_eq,ih]
    constructor
    · rintro (one | ⟨i,hi,found⟩)
      · exact ⟨0,by omega,one⟩
      · exact ⟨i+1,by omega,(advance _ (i+1) _).symm.trans found⟩
    · rintro ⟨i,hi,hit⟩
      cases i with
      | zero => exact Or.inl hit
      | succ i => exact Or.inr ⟨i,by omega,(advance _ (i+1) _).trans hit⟩

private theorem window_size (q : State) (t n : Nat) : (window q t n).length=n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp only [window,List.length_cons,ih]

private theorem word_size (n : Nat) (short : Bool) (v : List Nat) (hv : v∈words n short) :
    v.length=n := by
  induction n generalizing short v with
  | zero =>
    have e : v=[] := by simpa [words] using hv
    simp only [e,List.length_nil]
  | succ n ih =>
    have tag (a : Nat) (s : Bool) (h : v∈(words n s).map (a :: ·)) : v.length=n+1 := by
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      exact congrArg Nat.succ (ih s u hu)
    cases short with
    | false =>
      change v∈_ ++ (_ ++ _) at hv
      rcases List.mem_append.mp hv with z | tail
      · exact tag 0 false z
      · rcases List.mem_append.mp tail with o | b
        · exact tag 1 true o
        · exact tag 2 false b
    | true =>
      rcases List.mem_append.mp hv with o | b
      · exact tag 1 true o
      · exact tag 2 false b

private theorem window_entry (q : State) (t n i : Nat) (hi : i<n) :
    (window q t n).getD i 0=q (t+i) := by
  induction n generalizing t i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change (window q (t+1) n).getD i 0=q (t+(i+1))
      rw [ih (t+1) i (by omega),show t+1+i=t+(i+1) by omega]

private theorem signal_clock (p : Nat) (v : List Nat) : Periodic p (stream p v) := by
  intro t
  simp only [stream,Nat.add_mod_right]

private theorem move_clock {q : State} {p : Nat} (per : Periodic p q) : Periodic p (move q) := by
  intro t
  unfold move
  rw [show t+p+1=t+1+p by omega,per (t+1),per t]

private theorem run_clock {q : State} {p : Nat} (per : Periodic p q) (n : Nat) :
    Periodic p (applyN move n q) := by
  induction n with
  | zero => exact per
  | succ n ih => exact move_clock ih

private theorem read_window {p : Nat} {q : State} (pos : 0<p) (per : Periodic p q) :
    stream p (window q 0 p)=q := by
  funext t
  change (window q 0 p).getD (t%p) 0=q t
  rw [window_entry q 0 p _ (Nat.mod_lt t pos),Nat.zero_add]
  exact (reduce_phase pos per t).symm

private theorem window_stream (p : Nat) (v : List Nat) (len : v.length=p) :
    window (stream p v) 0 p=v := by
  apply List.ext_getElem ((window_size _ _ _).trans len.symm)
  intro i h₁ h₂
  rw [List.getElem_eq_getD 0,List.getElem_eq_getD 0,window_entry _ _ _ _ (by omega),
    Nat.zero_add]
  change v.getD (i%p) 0=v.getD i 0
  rw [Nat.mod_eq_of_lt (by omega)]

theorem iterates {q : State} {p : Nat} (pos : 0<p) (per : Periodic p q) (n : Nat) :
    applyN (next p) n (window q 0 p)=window (applyN move n q) 0 p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change window (move (stream p (applyN (next p) n (window q 0 p)))) 0 p=_
    exact congrArg (fun r => window (move r) 0 p)
      ((congrArg (stream p) ih).trans (read_window pos (run_clock per n)))

theorem exact_profiles (p : Nat) (pos : 0<p) (v : List Nat) :
    v∈catalogue p ↔ ∃ X : SpaceTime, W51.SevenHistory.Evolves X ∧
      Clocks p X ∧ window (label X 0) 0 p=v := by
  constructor
  · intro member
    obtain ⟨inWords,yes⟩ := List.mem_filter.mp member
    obtain ⟨i,_,cycle⟩ := (seek_spec p v (fib (2*p+2)) v).mp yes
    let q := stream p v
    have per : Periodic p q := signal_clock p v
    have start : window q 0 p=v := window_stream p v (word_size p false v inWords)
    have step := iterates pos per (i+1)
    rw [start,cycle] at step
    have ret := congrArg (stream p) step.symm
    rw [read_window pos (run_clock per (i+1))] at ret
    obtain ⟨X,ex,clock,binding⟩ :=
      (realizes p pos q).mpr ⟨per,i+1,by omega,ret⟩
    exact ⟨X,ex,clock,by rw [binding,start]⟩
  · rintro ⟨X,ex,cx,rfl⟩
    apply List.mem_filter.mpr
    refine ⟨clock_in_words ex 0 0 p,?_⟩
    obtain ⟨d,dp,bound,ret⟩ := recurrent ex p pos cx 0
    have per : Periodic p (label X 0) := by
      intro t
      unfold label
      rw [cx 0,cx (0+1)]
    apply (seek_spec p _ (fib (2*p+2)) _).mpr
    refine ⟨d-1,by omega,?_⟩
    rw [show d-1+1=d by omega,iterates pos per d,ret]

private theorem tagged (a : Nat) {xs : List (List Nat)} (h : xs.Nodup) :
    (xs.map (a :: ·)).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun ne eq => ne (List.cons.inj eq).2) h)

private theorem different (a b : Nat) (ne : a≠b) (xs ys : List (List Nat)) :
    ∀ u∈xs.map (a :: ·), ∀ v∈ys.map (b :: ·), u≠v := by
  intro u hu v hv eq
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
  exact ne (List.cons.inj eq).1

private theorem word_nodup (n : Nat) (short : Bool) : (words n short).Nodup := by
  induction n generalizing short with
  | zero => simp [words]
  | succ n ih =>
    let A := words n false
    let B := words n true
    have tail : (B.map (1 :: ·) ++ A.map (2 :: ·)).Nodup :=
      List.pairwise_append.mpr ⟨tagged 1 (ih true),tagged 2 (ih false),different 1 2 (by decide) B A⟩
    cases short with
    | true => exact tail
    | false =>
      apply List.pairwise_append.mpr
      refine ⟨tagged 0 (ih false),tail,?_⟩
      intro u hu v hv
      rcases List.mem_append.mp hv with one | two
      · exact different 0 1 (by decide) A B _ hu _ one
      · exact different 0 2 (by decide) A A _ hu _ two

theorem no_duplicates (p : Nat) : (catalogue p).Nodup :=
  List.Pairwise.filter _ (word_nodup p false)

#print axioms no_duplicates
#print axioms iterates
#print axioms exact_profiles
end W51.PeriodicCatalogue
