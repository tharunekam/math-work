module
prelude
public import ListTripleBridge

@[expose] public section
namespace Erdos41.LowerOrderInsertionTransport

def AtMost (P : Nat → Prop) (h : Nat) : Prop :=
  ∀ u v : List Nat, (∀x∈u,P x) → (∀x∈v,P x) →
    u.length=v.length → u.length≤h → u.sum=v.sum → u.Perm v

def mass (w : Nat → Nat) (xs : List Nat) : Nat := (xs.map w).sum

private theorem plus_sum (xs ys : List Nat) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.cons_append,List.sum_cons,ih]
    omega

private theorem repeat_sum (k a : Nat) : (List.replicate k a).sum=k*a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ,List.sum_cons,ih,Nat.succ_mul]
    omega

private theorem plus_mass (w : Nat → Nat) (xs ys : List Nat) :
    mass w (xs++ys)=mass w xs+mass w ys := by
  simp only [mass,List.map_append,plus_sum]

private theorem repeat_mass (w : Nat → Nat) (k a : Nat) :
    mass w (List.replicate k a)=k*w a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change w a+mass w (List.replicate k a)=(k+1)*w a
    rw [Nat.succ_mul]
    omega

private theorem supported {P : Nat → Prop} {p n : List Nat} {k a : Nat}
    (hp : ∀x∈p,P x) (hn : ∀x∈n,P x) (ha : P a) :
    ∀x∈p++n++List.replicate k a,P x := by
  intro x hx
  rcases List.mem_append.mp hx with old|rep
  · rcases List.mem_append.mp old with pm|nm
    · exact hp _ pm
    · exact hn _ nm
  · have same : x=a := by
      induction k with
      | zero => exact False.elim (List.not_mem_nil rep)
      | succ k ih =>
        rcases List.mem_cons.mp rep with same|rest
        · exact same
        · exact ih rest
    exact same.symm ▸ ha

/-- One change of grid input transports every vertex weight, regardless
of how far away the old obstruction vertices are. -/
theorem step {P : Nat → Prop} {h k a b : Nat} (B : AtMost P h)
    {p q n m : List Nat}
    (hp : ∀x∈p,P x) (hq : ∀x∈q,P x) (hn : ∀x∈n,P x) (hm : ∀x∈m,P x)
    (ha : P a) (hb : P b) (lengths : q.length+n.length=p.length+m.length)
    (budget : q.length+n.length+k≤h)
    (eq : q.sum+n.sum+k*a=p.sum+m.sum+k*b) (w : Nat → Nat) :
    mass w q+mass w n+k*w a=mass w p+mass w m+k*w b := by
  have perm := B (q++n++List.replicate k a) (p++m++List.replicate k b)
    (supported hq hn ha) (supported hp hm hb)
    (by simp only [List.length_append,List.length_replicate]; omega)
    (by simpa only [List.length_append,List.length_replicate] using budget)
    (by simpa only [plus_sum,repeat_sum] using eq)
  have moved : mass w (q++n++List.replicate k a)=mass w (p++m++List.replicate k b) :=
    (perm.map w).sum_nat
  simpa only [plus_mass,repeat_mass] using moved

theorem path_impossible (p n : Nat → Nat) (r k d : Nat) (within : k≤r)
    (terminal : p d≤r) (initial : n 0≤r-k) (long : 2*r-k<k*d)
    (moves : ∀j,j<d → p (j+1)+n j=p j+n (j+1)+k) : False := by
  have total (j : Nat) (bound : j≤d) : p j+n 0=p 0+n j+k*j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have old := ih (by omega)
      have next := moves j (by omega)
      rw [Nat.mul_succ]
      omega
  have last := total d (Nat.le_refl d)
  omega

end Erdos41.LowerOrderInsertionTransport
#print axioms Erdos41.LowerOrderInsertionTransport.step
#print axioms Erdos41.LowerOrderInsertionTransport.path_impossible
