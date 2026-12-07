import Init

/-! Bilateral trajectories of a finite deterministic map consist entirely
of cyclic vertices. A single vertex determines the entire trajectory.
The finite set may be specified by any bounded injective numerical code. -/
namespace W51.BilateralFiniteMap

def iter {α : Type} (f : α → α) (x : α) : Nat → α
  | 0 => x
  | n+1 => f (iter f x n)

def Cyclic {α : Type} (f : α → α) (x : α) := ∃ p : Nat, 0<p ∧ iter f x p=x

theorem iter_add {α : Type} (f : α → α) (x : α) (a b : Nat) :
    iter f x (a+b)=iter f (iter f x a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg f ih

private theorem iter_commute {α : Type} (f : α → α) (x : α) (a b : Nat) :
    iter f (iter f x a) b=iter f (iter f x b) a := by
  rw [←iter_add,←iter_add,Nat.add_comm a b]

private theorem multiples {α : Type} (f : α → α) (x : α) (p : Nat) (loop : iter f x p=x) (n : Nat) :
    iter f x (p*n)=x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,iter_add,ih,loop]

theorem cycle_injective {α : Type} (f : α → α) {x y : α}
    (cx : Cyclic f x) (cy : Cyclic f y) (same : f x=f y) : x=y := by
  obtain ⟨p,hp,hx⟩ := cx
  obtain ⟨q,hq,hy⟩ := cy
  have xp := multiples f x p hx q
  have yp := multiples f y q hy p
  rw [Nat.mul_comm q p] at yp
  have pos := Nat.mul_pos hp hq
  obtain ⟨n,eq⟩ : ∃ n, p*q=1+n := ⟨p*q-1,by omega⟩
  rw [eq,iter_add] at xp yp
  change iter f (f x) n=x at xp
  change iter f (f y) n=y at yp
  rw [same] at xp
  exact xp.symm.trans yp

private theorem repeatCode : ∀ (n : Nat) (xs : List Nat), xs.length=n →
    ∀ f : Nat → Nat, (∀ i, i≤n → f i∈xs) → ∃ i j, i<j ∧ j≤n ∧ f i=f j
  | 0, xs, len, f, mem => by
    have first := mem 0 (Nat.le_refl _)
    have empty : xs=[] := List.length_eq_zero_iff.mp len
    simp [empty] at first
  | n+1, xs, len, f, mem => by
    by_cases again : ∃ i, i≤n ∧ f 0=f (i+1)
    · obtain ⟨i,small,same⟩ := again
      exact ⟨0,i+1,by omega,by omega,same⟩
    · have first := mem 0 (Nat.zero_le _)
      have size : (xs.erase (f 0)).length=n := by rw [List.length_erase_of_mem first,len]; omega
      have next (i : Nat) (le : i≤n) : f (i+1)∈xs.erase (f 0) := by
        have ne : f (i+1)≠f 0 := fun eq => again ⟨i,le,eq.symm⟩
        exact (List.mem_erase_of_ne ne).mpr (mem _ (by omega))
      obtain ⟨i,j,lt,hi,e⟩ := repeatCode n _ size (fun t => f (t+1)) next
      exact ⟨i+1,j+1,by omega,by omega,e⟩

def Chain {α : Type} (f : α → α) (g : Int → α) := ∀ i, f (g (i+1))=g i

theorem backward {α : Type} {f : α → α} {g : Int → α} (chain : Chain f g) (i : Int) (n : Nat) :
    iter f (g i) n=g (i-n) := by
  induction n with
  | zero => simp only [iter,Int.natCast_zero,Int.sub_zero]
  | succ n ih =>
    rw [iter,ih]
    have one := chain (i-(↑(n+1):Int))
    rw [show i-(↑(n+1):Int)+1=i-n by omega] at one
    exact one

theorem local_cycle {α : Type} {f : α → α} {g : Int → α} (chain : Chain f g)
    (code : α → Nat) (N : Nat) (inside : ∀ x, code x<N)
    (decode : ∀ x y, code x=code y → x=y) (i : Int) :
    ∃ p, 0<p ∧ p≤N ∧ iter f (g i) p=g i := by
  let obs := fun a : Nat => code (g (i+a))
  obtain ⟨a,b,lt,hi,e⟩ := repeatCode N (List.range N) List.length_range obs
    (fun j _ => List.mem_range.mpr (inside _))
  have eq : g (i+a)=g (i+b) := decode _ _ e
  let p := b-a
  have first := backward chain (i+b) p
  rw [show i+b-(p:Int)=i+a by dsimp [p]; omega,←eq] at first
  have base := backward chain (i+a) a
  rw [show i+a-(a:Int)=i by omega] at base
  refine ⟨p,by dsimp [p]; omega,by dsimp [p]; omega,?_⟩
  rw [←base,iter_commute f (g (i+a)) a p,first]

theorem unique_chain {α : Type} {f : α → α} {g h : Int → α} (cg : Chain f g) (ch : Chain f h)
    (gc : ∀ i, Cyclic f (g i)) (hc : ∀ i, Cyclic f (h i)) (same : g 0=h 0) : g=h := by
  have right (n : Nat) : g (n:Int)=h (n:Int) := by
    induction n with
    | zero => exact same
    | succ n ih =>
      apply cycle_injective f (gc _) (hc _)
      change f (g ((n:Int)+1))=f (h ((n:Int)+1))
      rw [cg,ch,ih]
  funext i
  cases i with
  | ofNat n => exact right n
  | negSucc n =>
    have a := backward cg 0 (n+1)
    have b := backward ch 0 (n+1)
    rw [same] at a
    exact a.symm.trans b

theorem spatial_period {α : Type} {f : α → α} {g : Int → α} (chain : Chain f g)
    (code : α → Nat) (N : Nat) (inside : ∀ x, code x<N)
    (decode : ∀ x y, code x=code y → x=y) :
    ∃ p, 0<p ∧ p≤N ∧ ∀ i, g (i+p)=g i := by
  have cycles (i : Int) : Cyclic f (g i) := by
    obtain ⟨p,pos,_,back⟩ := local_cycle chain code N inside decode i
    exact ⟨p,pos,back⟩
  obtain ⟨p,pos,small,loop⟩ := local_cycle chain code N inside decode 0
  have orig := backward chain 0 p
  have zero : g (0-(p:Int))=g 0 := orig.symm.trans loop
  let h := fun i : Int => g (i-p)
  have ch : Chain f h := by
    intro i
    change f (g (i+1-p))=g (i-p)
    rw [show i+1-p=i-p+1 by omega,chain]
  have equal := unique_chain ch chain (fun i => cycles (i-p)) cycles zero
  refine ⟨p,pos,small,fun i => ?_⟩
  have e := congrFun equal (i+p)
  change g (i+p-p)=g (i+p) at e
  simpa only [Int.add_sub_cancel] using e.symm

#print axioms iter_add
#print axioms cycle_injective
#print axioms local_cycle
#print axioms unique_chain
#print axioms spatial_period
end W51.BilateralFiniteMap
