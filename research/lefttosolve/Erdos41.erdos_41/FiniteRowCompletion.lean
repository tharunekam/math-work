module
prelude
public import CrossingHorizon
public import PrefixTransplant

@[expose] public section
namespace Erdos41.FiniteRowCompletion
open CrossingHorizon ListTripleBridge

def prefix (f : Nat → Nat) (L : Nat) (x : Nat) := ∃i,i≤L ∧ f i=x

def complete (f : Nat → Nat) (L i : Nat) :=
  if i≤L then f i else (f L+1)*4^(i-L)

theorem agree (f : Nat → Nat) (L i : Nat) (le : i≤L) : complete f L i=f i := by
  rw [complete,if_pos le]

theorem monotone_unique {P Q : Nat → Prop} (hq : Unique Q) (sub : ∀x,P x → Q x) : Unique P :=
  fun u v hu hv => hq u v (fun x hx => sub x (hu x hx)) (fun x hx => sub x (hv x hx))

private theorem zeros (u : List Nat) (all_ : ∀x∈u,x=0) : u=List.replicate u.length 0 := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    have x0 := all_ x List.mem_cons_self
    have rep := ih (fun q hq => all_ q (List.mem_cons_of_mem _ hq))
    rw [List.length_cons,List.replicate_succ,x0]
    exact congrArg (List.cons 0) rep

private theorem singleton_zero : Unique (fun x => x=0) := by
  intro u v hu hv h1 h2 _
  have eq : u=v := (zeros u hu).trans (by rw [h1,←h2,←zeros v hv])
  rw [eq]

theorem append_large (P : Nat → Prop) (valid : Unique P) (p M x : Nat) (hp : P p)
    (cap : ∀y,P y → y≤M) (big : 3*M<x) : Unique (fun y => P y ∨ y=x) := by
  let T := fun z : Nat => z=0
  have injected := PrefixTransplant.graft_B3 (T:=T) (r:=x) (L:=3*x+1) valid singleton_zero
    p 0 hp rfl cap (by omega) (by omega)
  apply monotone_unique injected
  intro y hy
  rcases hy with hy | rfl
  · exact Or.inl hy
  · exact Or.inr ⟨0,rfl,by simp⟩

theorem tail_step (f : Nat → Nat) (L i : Nat) (le : L≤i) : 3*complete f L i<complete f L (i+1) := by
  by_cases eq : i=L
  · subst i
    rw [agree f L L (Nat.le_refl _),complete,if_neg (by omega),show L+1-L=1 by omega,Nat.pow_one]
    omega
  · have gt : L<i := by omega
    rw [complete,if_neg (by omega),complete,if_neg (by omega),show i+1-L=(i-L)+1 by omega,Nat.pow_succ,←Nat.mul_assoc]
    have pos := Nat.mul_pos (Nat.succ_pos (f L)) (show 0<4^(i-L) from Nat.pow_pos (by decide))
    omega

theorem increasing (f : Nat → Nat) (L : Nat) (ord : ∀i,i<L → f i<f (i+1)) :
    Increasing (complete f L) := by
  have step (i : Nat) : complete f L i<complete f L (i+1) := by
    by_cases before : i<L
    · rw [agree f L i (by omega),agree f L (i+1) (by omega)]; exact ord i before
    · have h := tail_step f L i (by omega); omega
  intro i j lt
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases eq : i=j
    · subst i; exact step j
    · exact Nat.lt_trans (ih (by omega)) (step j)

private theorem bound_list (f : Nat → Nat) (u : List Nat) (in_ : ∀x∈u,∃i,f i=x) :
    ∃k,∀x∈u,prefix f k x := by
  induction u with
  | nil => exact ⟨0,fun _ h => (List.not_mem_nil h).elim⟩
  | cons x xs ih =>
    obtain ⟨i,eq⟩ := in_ x List.mem_cons_self
    obtain ⟨k,covers⟩ := ih (fun y hy => in_ y (List.mem_cons_of_mem _ hy))
    refine ⟨i+k,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨i,by omega,eq⟩
    · obtain ⟨j,jk,hj⟩ := covers y hy
      exact ⟨j,by omega,hj⟩

/-- Every increasing finite integer B₃ row admits an infinite increasing
B₃ extension. All values through the prescribed last rank are unchanged. -/
theorem unique (f : Nat → Nat) (L : Nat) (ord : ∀i,i<L → f i<f (i+1)) (seed : Unique (prefix f L)) :
    Unique (fun x => ∃i,complete f L i=x) := by
  let g := complete f L
  have mono_ := increasing f L ord
  have stages (k : Nat) : Unique (prefix g (L+k)) := by
    induction k with
    | zero =>
      apply monotone_unique seed
      rintro x ⟨i,hi,ei⟩
      exact ⟨i,by omega,by rw [←agree f L i (by omega)]; exact ei⟩
    | succ k ih =>
      let m := L+k
      have ins := append_large (prefix g m) ih (g 0) (g m) (g (m+1)) ⟨0,Nat.zero_le _,rfl⟩
        (by rintro y ⟨i,im,rfl⟩; exact mono mono_ im) (tail_step f L m (by dsimp only [m]; omega))
      apply monotone_unique ins
      rintro y ⟨i,hi,rfl⟩
      by_cases le : i≤m
      · exact Or.inl ⟨i,le,rfl⟩
      · have eq : i=m+1 := by dsimp only [m] at *; omega
        exact Or.inr (congrArg g eq)
  intro u v hu hv ul vl eq
  obtain ⟨a,ua⟩ := bound_list g u hu
  obtain ⟨b,vb⟩ := bound_list g v hv
  apply stages (a+b) u v _ _ ul vl eq
  · intro y hy; obtain ⟨i,ia,ei⟩ := ua y hy; exact ⟨i,by omega,ei⟩
  · intro y hy; obtain ⟨i,ib,ei⟩ := vb y hy; exact ⟨i,by omega,ei⟩

end Erdos41.FiniteRowCompletion
#print axioms Erdos41.FiniteRowCompletion.append_large
#print axioms Erdos41.FiniteRowCompletion.increasing
#print axioms Erdos41.FiniteRowCompletion.unique
