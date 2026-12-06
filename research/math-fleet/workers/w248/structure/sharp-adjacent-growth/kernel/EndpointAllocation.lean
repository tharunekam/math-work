prelude
import Init.Omega

namespace MO515077.EndpointAllocation

structure Arc where
  source : Nat
  target : Nat
  left : Nat
  right : Nat
  deriving DecidableEq, Inhabited

def mass (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => mass f n+f n

theorem mass_congr {f g : Nat → Nat} (n : Nat) (h : ∀ i, i<n → f i=g i) :
    mass f n=mass g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change mass f n+f n=mass g n+g n
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem mass_add (f g : Nat → Nat) (n : Nat) :
    mass (fun i => f i+g i) n=mass f n+mass g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [mass,ih]; omega

theorem mass_scale (p : Nat → Nat) (a n : Nat) :
    mass (fun i => a*p i) n=a*mass p n := by
  induction n with
  | zero => simp [mass]
  | succ n ih => simp [mass,ih,Nat.mul_add]

theorem mass_zero (n : Nat) : mass (fun _ => 0) n=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [mass] using ih

theorem mass_delta (v a n : Nat) :
    mass (fun i => if i=v then a else 0) n = if v<n then a else 0 := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    simp only [mass,ih]
    by_cases eq : n=v
    · subst v; simp
    · by_cases lt : v<n
      · simp [eq,lt,show v<n+1 by omega]
      · simp [eq,lt,show ¬v<n+1 by omega]

theorem delta_mul (i v w : Nat) (p : Nat → Nat) :
    (if i=v then w else 0)*p i=if i=v then w*p v else 0 := by
  by_cases h : i=v <;> simp [h]

def load : List Arc → Nat → Nat
  | [], _ => 0
  | e::es, i => (if i=e.source then e.left else 0) +
      ((if i=e.target then e.right else 0)+load es i)

def charge (p : Nat → Nat) : List Arc → Nat
  | [] => 0
  | e::es => e.left*p e.source+(e.right*p e.target+charge p es)

def valid (m u : Nat) (es : List Arc) : Bool :=
  es.all (fun e => decide (e.source<m ∧ e.target<m ∧ e.left+e.right=u))

theorem valid_cons {m u : Nat} {e : Arc} {es : List Arc} (h : valid m u (e::es)=true) :
    (e.source<m ∧ e.target<m ∧ e.left+e.right=u) ∧ valid m u es=true := by
  simpa [valid] using h

theorem load_identity (m u : Nat) (p : Nat → Nat) (es : List Arc)
    (ok : valid m u es=true) : mass (fun i => load es i*p i) m=charge p es := by
  induction es with
  | nil => simpa [load,charge] using mass_zero m
  | cons e es ih =>
    obtain ⟨⟨hs,ht,_⟩,rest⟩ := valid_cons ok
    calc
      _ = mass (fun i => (if i=e.source then e.left*p e.source else 0) +
          ((if i=e.target then e.right*p e.target else 0)+load es i*p i)) m := by
        apply mass_congr
        intro i _
        simp only [load,Nat.add_mul,delta_mul]
      _ = _ := by
        rw [mass_add,mass_add,mass_delta,mass_delta,ih rest]
        simp [hs,ht,charge]

def tally (selected : Arc → Nat) : List Arc → Nat
  | [] => 0
  | e::es => selected e+tally selected es

theorem charge_bounds (m u : Nat) (p : Nat → Nat) (selected : Arc → Nat)
    (es : List Arc) (ok : valid m u es=true)
    (h : ∀ e, e ∈ es → selected e ≤ p e.source ∧ selected e ≤ p e.target) :
    u*tally selected es≤charge p es := by
  induction es with
  | nil => simp [tally,charge]
  | cons e es ih =>
    obtain ⟨⟨_,_,total⟩,rest⟩ := valid_cons ok
    obtain ⟨hs,ht⟩ := h e (by simp)
    have tail := ih rest (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have edge : u*selected e ≤ e.left*p e.source + e.right*p e.target := by
      rw [← total,Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hs) (Nat.mul_le_mul_left _ ht)
    simp only [tally,charge,Nat.mul_add]
    omega

theorem density (m u v : Nat) (es : List Arc) (ok : valid m u es=true)
    (balanced : ∀ i : Fin m, load es i.val=v)
    (p : Nat → Nat) (selected : Arc → Nat)
    (h : ∀ e, e ∈ es → selected e ≤ p e.source ∧ selected e ≤ p e.target) :
    u*tally selected es ≤ v*mass p m := by
  calc
    _ ≤ charge p es := charge_bounds m u p selected es ok h
    _ = mass (fun i => load es i*p i) m := (load_identity m u p es ok).symm
    _ = mass (fun i => v*p i) m := by
      apply mass_congr
      intro i hi
      rw [balanced ⟨i,hi⟩]
    _ = _ := mass_scale p v m

/-- Full unused edges can pay for signed central corrections. -/
theorem central_transfer (den num hprev hnext cprev cnext missing : Nat)
    (proj : den*(hnext+missing) ≤ num*hprev)
    (paid : den*cnext ≤ num*cprev+2*(den*missing)) :
    den*(2*hnext+cnext) ≤ num*(2*hprev+cprev) := by
  have hd : den*(2*hnext)=2*(den*hnext) := by
    rw [← Nat.mul_assoc, Nat.mul_comm den 2, Nat.mul_assoc]
  have hn : num*(2*hprev)=2*(num*hprev) := by
    rw [← Nat.mul_assoc, Nat.mul_comm num 2, Nat.mul_assoc]
  rw [Nat.mul_add,hd,Nat.mul_add,hn]
  rw [Nat.mul_add] at proj
  omega

#print axioms load_identity
#print axioms charge_bounds
#print axioms density
#print axioms central_transfer
end MO515077.EndpointAllocation
