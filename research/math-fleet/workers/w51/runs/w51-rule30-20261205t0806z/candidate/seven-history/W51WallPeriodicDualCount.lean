import W51WallPeriodicDual

/-! A temporally P-periodic full spacetime yields a recurrent state of
the ternary spatial map at each column. The length of a return is at
most F_(2P+2), uniformly over the complete two-sided configuration.
This improves the counting bound 4^P from the sponsor's
Rule30Equivalents.PeriodicPoints for the zero-velocity case. -/
namespace W51.PeriodicDualCount

open W51.PeriodicDual W51.WallPeriodicGap W51.WallPeriodicSpatial

def Clocks (p : Nat) (X : SpaceTime) := ∀ c, Periodic p (fun t => X t c)

def applyN {α : Type} (f : α → α) : Nat → α → α
  | 0,x => x
  | k+1,x => f (applyN f k x)

private theorem add {α : Type} (f : α → α) (m n : Nat) (x : α) :
    applyN f (m+n) x=applyN f n (applyN f m x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

private theorem commute {α : Type} (f : α → α) (m n : Nat) (x : α) :
    applyN f m (applyN f n x)=applyN f n (applyN f m x) := by
  rw [←add,←add,Nat.add_comm n m]

private theorem along {X : SpaceTime} (ex : W51.SevenHistory.Evolves X) (c : Int) (n : Nat) :
    applyN move n (label X c)=label X (c-(n:Int)) := by
  induction n with
  | zero => simp [applyN]
  | succ n ih =>
    change move (applyN move n (label X c))=_
    rw [ih,←left_step ex,show c-(n:Int)-1=c-((n+1:Nat):Int) by omega]

def window (s : State) (t : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => s t :: window s (t+1) n

private theorem window_read {s u : State} (n t : Nat)
    (eq : window s t n=window u t n) (i : Nat) (hi : i<n) : s (t+i)=u (t+i) := by
  induction n generalizing t i with
  | zero => omega
  | succ n ih =>
    obtain ⟨h,tail⟩ := List.cons.inj eq
    cases i with
    | zero => exact h
    | succ i =>
      have res := ih (t+1) tail i (by omega)
      simpa only [show t+1+i=t+(i+1) by omega] using res

private theorem state_clock {X : SpaceTime} {p : Nat} (per : Clocks p X) (c : Int) (t : Nat) :
    label X c (t+p)=label X c t := by
  unfold label
  rw [per c,per (c+1)]

private theorem cut {X : SpaceTime} (ex : W51.SevenHistory.Evolves X) (c : Int) :
    W51.ForcedHalf.Evolves (fun t => X t (c+2))
      (fun t j => X t (c+1-(j:Int))) := by
  constructor
  · intro t
    have rule := ex t (c+1)
    simpa only [Int.natCast_zero,Int.sub_zero,Int.natCast_one,show c+1+1=c+2 by omega] using rule
  · intro t j
    have rule := ex t (c+1-((j+1:Nat):Int))
    rw [show c+1-((j+1:Nat):Int)-1=c+1-((j+2:Nat):Int) by omega,
      show c+1-((j+1:Nat):Int)+1=c+1-(j:Int) by omega] at rule
    exact rule

theorem clock_in_words {X : SpaceTime} (ex : W51.SevenHistory.Evolves X) (c : Int) (t n : Nat) :
    window (label X c) t n∈words n false := by
  let Y (a j : Nat) := X a (c+1-(j:Int))
  have eq (k a : Nat) : profile Y 0 a k=window (label X c) a k := by
    induction k generalizing a with
    | zero => rfl
    | succ k ih =>
      simp only [profile,window,read,Y,label,Int.natCast_one,Int.natCast_zero,
        Int.sub_zero,show c+1-1=c by omega,ih]
  rw [←eq]
  exact profile_mem (cut ex c) 0 t n

theorem window_faithful {X Y : SpaceTime} {p : Nat} (pos : 0<p)
    (cx : Clocks p X) (cy : Clocks p Y) {a b : Int}
    (eq : window (label X a) 0 p=window (label Y b) 0 p) : label X a=label Y b := by
  funext t
  have hx := reduce_phase (a:=label X a) pos (fun t => state_clock cx a t) t
  have hy := reduce_phase (a:=label Y b) pos (fun t => state_clock cy b t) t
  have inside : label X a (t%p)=label Y b (t%p) :=
    by simpa only [Nat.zero_add] using window_read p 0 eq (t%p) (Nat.mod_lt t pos)
  exact hx.trans (inside.trans hy.symm)

theorem recurrent {X : SpaceTime} (ex : W51.SevenHistory.Evolves X)
    (p : Nat) (pos : 0<p) (per : Clocks p X) (c : Int) :
    ∃ d, 0<d ∧ d≤fib (2*p+2) ∧ applyN move d (label X c)=label X c := by
  let f (i : Nat) := window (label X (c+(i:Int))) 0 p
  obtain ⟨a,b,lt,bound,eq⟩ := index_collision (words p false) f
    (fun i => clock_in_words ex (c+(i:Int)) 0 p)
  have same := window_faithful pos per per eq
  let d := b-a
  have cycle : applyN move d (label X (c+(a:Int)))=label X (c+(a:Int)) := by
    calc
      applyN move d (label X (c+(a:Int)))=applyN move d (label X (c+(b:Int))) := congrArg _ same
      _ = label X (c+(b:Int)-(d:Int)) := along ex _ _
      _ = _ := by rw [show c+(b:Int)-(d:Int)=c+(a:Int) by dsimp only [d]; omega]
  have reach := along ex (c+(a:Int)) a
  rw [show c+(a:Int)-(a:Int)=c by omega] at reach
  refine ⟨d,by dsimp only [d]; omega,?_,?_⟩
  · rw [(word_counts p).1] at bound
    dsimp only [d]
    omega
  · rw [←reach,commute,cycle]

private theorem cycles_injective {α : Type} (f : α → α) {x y : α} {d e : Nat}
    (dp : 0<d) (ep : 0<e) (dx : applyN f d x=x) (ey : applyN f e y=y)
    (eq : f x=f y) : x=y := by
  have mult (z : α) (m : Nat) (back : applyN f m z=z) (k : Nat) : applyN f (k*m) z=z := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.succ_mul,add,ih,back]
  have atX := mult x d dx e
  have atY := mult y e ey d
  rw [Nat.mul_comm e d] at atX
  have same (n : Nat) : applyN f (n+1) x=applyN f (n+1) y := by
    induction n with
    | zero => exact eq
    | succ n ih => exact congrArg f ih
  have total := Nat.mul_pos dp ep
  have last := same (d*e-1)
  rw [show d*e-1+1=d*e by omega,atX,atY] at last
  exact last

theorem determined {X Y : SpaceTime} (ex : W51.SevenHistory.Evolves X)
    (ey : W51.SevenHistory.Evolves Y) (p : Nat) (pos : 0<p) (cx : Clocks p X) (cy : Clocks p Y)
    (eq : window (label X 0) 0 p=window (label Y 0) 0 p) : X=Y := by
  have same := window_faithful pos cx cy eq
  have right (n : Nat) : label X (n:Int)=label Y (n:Int) := by
    induction n with
    | zero => exact same
    | succ n ih =>
      let i := ((n+1:Nat):Int)
      obtain ⟨d,dp,_,dx⟩ := recurrent ex p pos cx i
      obtain ⟨e,ep,_,eyy⟩ := recurrent ey p pos cy i
      apply cycles_injective move dp ep dx eyy
      rw [←left_step ex,←left_step ey,show i-1=(n:Int) by dsimp only [i]; omega]
      exact ih
  have all (i : Int) : label X i=label Y i := by
    cases i with
    | ofNat n => exact right n
    | negSucc n =>
      have lx := along ex 0 (n+1)
      have ly := along ey 0 (n+1)
      have index : 0-((n+1:Nat):Int)=Int.negSucc n := by omega
      rw [index] at lx ly
      exact lx.symm.trans ((congrArg (applyN move (n+1)) same).trans ly)
  exact (recovered X).symm.trans ((congrArg decode (funext all)).trans (recovered Y))

/-- Any list of distinct full-line P-periodic spacetimes has at most
F_(2P+2) members. A starting row determines one complete spacetime,
so the same bound applies to all distinct configurations fixed by P ticks. -/
theorem population_bound (p : Nat) (pos : 0<p) (xs : List SpaceTime) (nd : xs.Nodup)
    (legal : ∀ X∈xs, W51.SevenHistory.Evolves X ∧ Clocks p X) : xs.length≤fib (2*p+2) := by
  let f := fun X : SpaceTime => window (label X 0) 0 p
  have unique : (xs.map f).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ nd
    intro X Y hx hy ne same
    exact ne (determined (legal X hx).1 (legal Y hy).1 p pos (legal X hx).2 (legal Y hy).2 same)
  have bound := unique.length_le_of_subset (l₂:=words p false) (by
    intro z hz
    obtain ⟨X,hx,rfl⟩ := List.mem_map.mp hz
    exact clock_in_words (legal X hx).1 0 0 p)
  simpa only [List.length_map,(word_counts p).1] using bound

#print axioms determined
#print axioms population_bound
#print axioms clock_in_words
#print axioms window_faithful
#print axioms recurrent
end W51.PeriodicDualCount
