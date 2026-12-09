prelude
import PhaseHalving

namespace Rule30SparsePairs
open Rule30WrapPhase (weight total)

def mass (f : Nat→Bool) (N : Nat) := total (fun t=>weight (f t)) N
def sparse (f : Nat→Bool) : Prop := ∀k:Nat,∃a,∀N,a≤N→k*mass f N≤N
def pairAt (f : Nat→Bool) (d : Nat) := fun t=>f t && f (t+d)

private theorem mono (f g : Nat→Nat) (h : ∀i,f i≤g i) (N : Nat) : total f N≤total g N := by
  induction N with | zero=>exact Nat.zero_le _ | succ N ih=>exact Nat.add_le_add ih (h N)

private theorem sum (f g : Nat→Nat) (N : Nat) : total (fun i=>f i+g i) N=total f N+total g N := by
  induction N with | zero=>rfl | succ N ih=>simp only [total,ih];omega

private theorem split (f : Nat→Nat) (a b : Nat) : total f (a+b)=total f a+total (fun i=>f (a+i)) b := by
  induction b with | zero=>simp [total] | succ b ih=>rw [Nat.add_succ,total,total,ih];omega

def isolated (f : Nat→Bool) : Nat→Nat→Bool
  | 0,t => f t
  | d+1,t => isolated f d t && !f (t+(d+1))

theorem isolated_iff (f : Nat→Bool) (d t : Nat) :
    isolated f d t=true ↔ f t=true ∧ ∀h,0<h→h≤d→f (t+h)=false := by
  induction d with
  | zero=>
    change f t=true ↔ f t=true ∧ _
    exact ⟨fun h=>⟨h,fun i lo hi=>by omega⟩,fun h=>h.1⟩
  | succ d ih=>
    rw [isolated,Bool.and_eq_true,Bool.not_eq_true',ih]
    constructor
    · rintro ⟨⟨old,all⟩,last⟩
      refine ⟨old,?_⟩
      intro h pos lo
      by_cases eq:h=d+1
      · subst h;exact last
      · exact all h pos (by omega)
    · rintro ⟨old,all⟩
      exact ⟨⟨old,fun h pos lo=>all h pos (by omega)⟩,all (d+1) (by omega) (Nat.le_refl _)⟩

def dropped (f : Nat→Bool) (d : Nat) := fun t=>f t && !isolated f d t

private theorem drop_step (f : Nat→Bool) (d t : Nat) :
    weight (dropped f (d+1) t)≤weight (dropped f d t)+weight (pairAt f (d+1) t) := by
  unfold dropped pairAt
  rw [isolated]
  cases f t <;> cases isolated f d t <;> cases f (t+(d+1)) <;> decide

theorem removed_sparse (f : Nat→Bool) (pairs : ∀d,sparse (pairAt f (d+1))) (d : Nat) :
    sparse (dropped f d) := by
  induction d with
  | zero=>
    have z (N : Nat) : mass (dropped f 0) N=0:=by
      induction N with
      | zero=>rfl
      | succ N ih=>
        change mass (dropped f 0) N+weight (f N && !f N)=0
        rw [ih];cases f N <;> rfl
    intro k;exact ⟨0,fun N _=>by rw [z,Nat.mul_zero];omega⟩
  | succ d ih=>
    intro k
    obtain ⟨a,A⟩:=ih (2*k)
    obtain ⟨b,B⟩:=pairs d (2*k)
    refine ⟨max a b,?_⟩
    intro N age
    have h:=mono _ _ (drop_step f d) N
    rw [sum] at h
    change mass (dropped f (d+1)) N≤mass (dropped f d) N+mass (pairAt f (d+1)) N at h
    have H:=Nat.mul_le_mul_left (2*k) h
    have l:=A N (by omega)
    have r:=B N (by omega)
    rw [Nat.mul_add] at H
    simp only [Nat.mul_assoc] at H l r
    omega

private theorem sum_of_off (f : Nat→Bool) (N : Nat) (off : ∀i,i<N→f i=false) : mass f N=0 := by
  induction N with
  | zero=>rfl
  | succ N ih=>
    change mass f N+weight (f N)=0
    rw [ih (fun i lt=>off i (by omega)),off N (by omega)]
    rfl

private theorem tile (f : Nat→Bool) (a d n : Nat) (lim:n≤d+1) :
    mass (fun i=>isolated f d (a+i)) n≤1 := by
  induction n with
  | zero=>exact Nat.zero_le _
  | succ n ih=>
    change mass (fun i=>isolated f d (a+i)) n+weight (isolated f d (a+n))≤1
    cases endbit:isolated f d (a+n)
    · exact ih (by omega)
    · have first:=((isolated_iff _ _ _).mp endbit).1
      have off (i : Nat) (lt:i<n) : isolated f d (a+i)=false:=by
        cases j:isolated f d (a+i)
        · rfl
        · have no:=((isolated_iff _ _ _).mp j).2 (n-i) (by omega) (by omega)
          rw [show a+i+(n-i)=a+n by omega,first] at no
          contradiction
      rw [sum_of_off _ _ off]
      decide

theorem isolated_bound (f : Nat→Bool) (d N : Nat) :
    mass (isolated f d) N≤N/(d+1)+1 := by
  let a:=d+1
  have block (q : Nat) : mass (isolated f d) (q*a)≤q:=by
    induction q with
    | zero=>simp [mass,total]
    | succ q ih=>
      have h:=tile f (q*a) d a (Nat.le_refl _)
      unfold mass at *
      rw [Nat.succ_mul,split]
      dsimp only at h
      omega
  have div:N/a*a+N%a=N:=by rw [Nat.mul_comm (N/a) a];exact Nat.div_add_mod N a
  have rest:=tile f (N/a*a) d (N%a) (Nat.le_of_lt (Nat.mod_lt _ (by dsimp [a];omega)))
  have large:=block (N/a)
  have cut:=split (fun i=>weight (isolated f d i)) (N/a*a) (N%a)
  rw [div] at cut
  unfold mass at *
  dsimp only at rest
  change total (fun t=>weight (isolated f d t)) N≤N/a+1
  omega

/-- If each positive fixed lag has zero upper pair density, the original set has
zero upper density. This uses only finite counts and explicit eventual inequalities. -/
theorem sparse_of_pairs (f : Nat→Bool) (pairs : ∀d,sparse (pairAt f (d+1))) : sparse f := by
  intro k
  by_cases kz:k=0
  · subst k;exact ⟨0,fun N _=>by simp⟩
  let d:=4*k-1
  have eq:d+1=4*k:=by dsimp [d];omega
  obtain ⟨a,A⟩:=removed_sparse f pairs d (2*k)
  refine ⟨max a (4*k),?_⟩
  intro N age
  have split_count:mass f N=mass (dropped f d) N+mass (isolated f d) N:=by
    unfold mass
    rw [←sum]
    apply congrArg (fun g=>total g N)
    funext i
    cases b:isolated f d i
    · simp [dropped,b,weight]
    · have hit:=((isolated_iff _ _ _).mp b).1
      simp [dropped,b,hit,weight]
  have separated:=isolated_bound f d N
  rw [eq] at separated
  have room:=Nat.div_mul_le_self N (4*k)
  rw [Nat.mul_comm] at room
  have scaled:=Nat.mul_le_mul_left (2*k) separated
  rw [Nat.mul_add,Nat.mul_one] at scaled
  have small:=A N (by omega)
  rw [split_count,Nat.mul_add]
  simp only [Nat.mul_assoc] at scaled room small
  omega

end Rule30SparsePairs
#print axioms Rule30SparsePairs.isolated_bound
#print axioms Rule30SparsePairs.sparse_of_pairs
