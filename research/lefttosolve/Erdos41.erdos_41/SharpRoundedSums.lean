module
prelude
public import Init.Grind
public import Init.GrindInstances.Ring.Nat
public import Init.Data.Nat.Div.Lemmas
public import Init.Data.List.Nat.Sum
public import Init.Omega

@[expose] public section
namespace Erdos41.SharpRoundedSums

def image (p q b x : Nat) := (p*x+b)/q
def remainder (p q b x : Nat) := (p*x+b)%q

theorem ledger (p q b : Nat) (xs : List Nat) :
    q*((xs.map (image p q b)).sum)+(xs.map (remainder p q b)).sum=
      p*xs.sum+xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have one : q*image p q b x+remainder p q b x=p*x+b := Nat.div_add_mod _ _
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.mul_add]
    omega

private theorem errors (p q b : Nat) (qpos : 0<q) (xs : List Nat) :
    (xs.map (remainder p q b)).sum≤xs.length*(q-1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h : remainder p q b x<q := Nat.mod_lt _ qpos
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- Floor-affine h-sum equality reflects through every safe rational
slope, including nonintegral slopes strictly below h. -/
theorem reflect (p q b h : Nat) (qpos : 0<q) (safe : h*(q-1)<p)
    (xs ys : List Nat) (lx : xs.length=h) (ly : ys.length=h)
    (equal : (xs.map (image p q b)).sum=(ys.map (image p q b)).sum) : xs.sum=ys.sum := by
  have ax := ledger p q b xs
  have ay := ledger p q b ys
  have ex := errors p q b qpos xs
  have ey := errors p q b qpos ys
  rw [lx] at ax ex
  rw [ly] at ay ey
  rw [equal] at ax
  have lift {a c : Nat} (less : a<c) : p*a+p≤p*c := by
    have le := Nat.mul_le_mul_left p (show a+1≤c by omega)
    simpa only [Nat.mul_add,Nat.mul_one] using le
  rcases Nat.lt_trichotomy xs.sum ys.sum with less|eq|less
  · have raised := lift less; omega
  · exact eq
  · have raised := lift less; omega

/-- Complete unit-discrepancy carry test, in both directions. -/
theorem collision_iff (p q b : Nat) (qpos : 0<q) (xs ys : List Nat)
    (sameLength : xs.length=ys.length) (old : xs.sum=ys.sum+1) :
    (xs.map (image p q b)).sum=(ys.map (image p q b)).sum ↔
    (xs.map (remainder p q b)).sum=(ys.map (remainder p q b)).sum+p := by
  have ax := ledger p q b xs
  have ay := ledger p q b ys
  rw [sameLength,old,Nat.mul_add,Nat.mul_one] at ax
  constructor
  · intro eq; rw [eq] at ax; omega
  · intro eq; rw [eq] at ax
    apply Nat.eq_of_mul_eq_mul_left qpos
    omega

theorem digit_capacity (q h m : Nat) (fit : m≤h*(q-1)) :
    ∃xs : List Nat,xs.length=h ∧ xs.sum=m ∧ ∀x∈xs,x≤q-1 := by
  induction h generalizing m with
  | zero =>
    simp only [Nat.zero_mul,Nat.le_zero] at fit
    subst m
    exact ⟨[],rfl,rfl,by simp⟩
  | succ h ih =>
    let t := min m (q-1)
    have left : m-t≤h*(q-1) := by
      rw [Nat.succ_mul] at fit
      dsimp only [t]
      omega
    obtain ⟨xs,len,tot,cap⟩ := ih (m-t) left
    refine ⟨t::xs,by simp [len],?_,?_⟩
    · simp only [List.sum_cons,tot]
      dsimp only [t]
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with eq|hx
      · subst x; dsimp only [t]; omega
      · exact cap x hx

end Erdos41.SharpRoundedSums
#print axioms Erdos41.SharpRoundedSums.reflect
#print axioms Erdos41.SharpRoundedSums.collision_iff
#print axioms Erdos41.SharpRoundedSums.digit_capacity
