import FieldExceptionalSignature
namespace Erdos132.FieldTables.Exceptional.Signature

def encode : (n : Nat) → (Fin n → Nat) → Nat
  | 0,_ => 0
  | n+1,f => f 0 + 4*encode n (fun j => f j.succ)

theorem encode_bound {n : Nat} (f : Fin n → Nat) (small : ∀ i,f i<4) : encode n f<4^n := by
  induction n with
  | zero => change 0 < 1; decide
  | succ n ih =>
    have h := ih (fun j => f j.succ) (fun j => small j.succ)
    have z := small (0 : Fin (n+1))
    simp only [encode,Nat.pow_succ]
    omega

theorem component_encode {n : Nat} (f : Fin n → Nat) (small : ∀ i,f i<4) (i : Fin n) :
    component i.val (encode n f)=f i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change (f 0+4*encode n (fun a => f a.succ))%4=f 0
      have := small (0 : Fin (n+1))
      omega
    · change component j.val ((f 0+4*encode n (fun a => f a.succ))/4)=f j.succ
      have := small (0 : Fin (n+1))
      have h : (f 0+4*encode n (fun a => f a.succ))/4=encode n (fun a => f a.succ) := by omega
      rw [h]
      exact ih _ (fun a => small a.succ) j

theorem encode_singleton {n : Nat} (m : Fin (n+1)) (f : Fin (n+1) → Nat)
    (atMark : f m=4) (other : ∀ i,i≠m → f i<4) :
    ∃ t<4^n,∀ i,spoke m.val t i.val=f i := by
  let lift (j : Fin n) : Fin (n+1) :=
    ⟨if j.val<m.val then j.val else j.val+1,by split <;> omega⟩
  let g : Fin n → Nat := fun j => f (lift j)
  have short (j : Fin n) : g j<4 := by
    apply other
    intro same
    have eq := congrArg Fin.val same
    dsimp [lift] at eq
    split at eq <;> omega
  refine ⟨encode n g,encode_bound g short,?_⟩
  intro i
  by_cases h : i=m
  · subst i
    simp [spoke,atMark]
  · have ne : i.val≠m.val := fun v => h (Fin.ext v)
    let j : Fin n := ⟨if i.val<m.val then i.val else i.val-1,by
      have hi := i.isLt
      have hm := m.isLt
      split <;> omega⟩
    have back : lift j=i := by
      apply Fin.ext
      dsimp [lift,j]
      by_cases lt : i.val < m.val
      · simp [lt]
      · have lower : ¬i.val-1 < m.val := by omega
        simp [lt,lower]
        omega
    rw [spoke,if_neg ne]
    change component j.val (encode n g)=f i
    rw [component_encode g short]
    exact congrArg f back

end Erdos132.FieldTables.Exceptional.Signature
#print axioms Erdos132.FieldTables.Exceptional.Signature.encode_singleton
