import Init

namespace PellExponent

def lifts (B q : Nat) (accepted : List Nat) (test : Nat → Bool) : List Nat :=
  (accepted.flatMap fun r => (List.range q).map fun j => r+B*j).filter test

theorem lift_sound (B q : Nat) (hb : 0 < B) (hq : 0 < q) (live : List Nat)
    (test : Nat → Bool) (m : Nat) (old : m % B ∈ live)
    (ok : test (m % (B*q)) = true) : m % (B*q) ∈ lifts B q live test := by
  let n := m % (B*q)
  have sub : n < B*q := Nat.mod_lt _ (Nat.mul_pos hb hq)
  have r : n % B = m % B := Nat.mod_mod_of_dvd m (Nat.dvd_mul_right B q)
  have quotient : n / B < q := (Nat.div_lt_iff_lt_mul hb).2 (by simpa [Nat.mul_comm] using sub)
  have decomp : n % B + B*(n/B) = n := Nat.mod_add_div n B
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨m%B,old,?_⟩,ok⟩
  apply List.mem_map.mpr
  exact ⟨n/B,List.mem_range.mpr quotient,by rw [← r];exact decomp⟩

structure Stage where
  factor : Nat
  positive : 0 < factor
  test : Nat → Bool

def run (b : Nat) (C : List Nat) : List Stage → Nat × List Nat
  | [] => (b,C)
  | s::ss => run (b*s.factor) (lifts b s.factor C s.test) ss

def admissible (m b : Nat) : List Stage → Prop
  | [] => True
  | s::ss => s.test (m % (b*s.factor)) = true ∧ admissible m (b*s.factor) ss

theorem all_lifts_sound (m b : Nat) (hb : 0 < b) (C : List Nat) (ss : List Stage)
    (h : m%b ∈ C) (needed : admissible m b ss) :
    m % (run b C ss).1 ∈ (run b C ss).2 := by
  induction ss generalizing b C with
  | nil => exact h
  | cons s ss ih =>
    exact ih _ (Nat.mul_pos hb s.positive) _ (lift_sound b s.factor hb s.positive C s.test m h needed.1) needed.2

theorem bounded_singleton {m b : Nat} {C : List Nat} {ss : List Stage}
    (hb : 0 < b) (h : m%b ∈ C) (needed : admissible m b ss)
    (bound : m < (run b C ss).1) (only : (run b C ss).2 = [0]) : m=0 := by
  have v:=all_lifts_sound m b hb C ss h needed
  rw [Nat.mod_eq_of_lt bound,only] at v
  simpa using v

#print axioms all_lifts_sound
#print axioms bounded_singleton

def iterate {S : Type} (step : S → S) (s : S) : Nat → S
  | 0 => s
  | n+1 => step (iterate step s n)

theorem iterate_add {S : Type} (step : S → S) (s : S) (a b : Nat) :
    iterate step s (a+b) = iterate step (iterate step s a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg step ih

theorem periodic_remainder {S : Type} (step : S → S) (s : S) (period : Nat)
    (closed : iterate step s period = s) (m : Nat) :
    iterate step s m = iterate step s (m%period) := by
  have cycles (q:Nat) : iterate step s (period*q) = s := by
    induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ,iterate_add,ih,closed]
  conv => lhs; rw [← Nat.mod_add_div m period, Nat.add_comm, iterate_add, cycles]

theorem residue_necessary {S : Type} (step : S → S) (s : S) (p m : Nat)
    (closed : iterate step s p=s) (ok : S → Bool) (h : ok (iterate step s m)=true) :
    ok (iterate step s (m%p))=true := by
  rwa [← periodic_remainder step s p closed m]

theorem centered {m B H r : Int} (hpos : 0 < H) (room : 2*H<B)
    (small : -H<m ∧ m<H) (left : H≤r) (right : r≤B-H)
    (residues : m%B=0 ∨ m%B=r) : m=0 := by
  by_cases sign : 0≤m
  · have hm : m%B=m := Int.emod_eq_of_lt sign (by omega)
    omega
  · have hm : (m+B)%B=m+B := Int.emod_eq_of_lt (by omega) (by omega)
    have eq : (m+B)%B=m%B := by rw [Int.add_emod];simp
    omega

theorem second_source_residues (m : Int)
    (range : -261343515594694278493002396838133657252149569800320989928323066835988937019930180713125619558572051742933725235366916080000000000000000000000000000000000000000000000000000000000000001000<m ∧ m<261343515594694278493002396838133657252149569800320989928323066835988937019930180713125619558572051742933725235366916080000000000000000000000000000000000000000000000000000000000000001000)
    (allowed : m%1574332716086022088854922023921592883322431531274527014684482800817988146436548469871331377237029816059539985728322411909796989547401081446206042364494878743896542278762881177180417422323362556093594400=0 ∨ m%1574332716086022088854922023921592883322431531274527014684482800817988146436548469871331377237029816059539985728322411909796989547401081446206042364494878743896542278762881177180417422323362556093594400=722644525416534729310456010980403290705378407798143547724024892178748657380710773055693091190767784420772452465459467761874027988970988204815888298456665652936117767300994638705765374181215599518371200) : m=0 :=
  centered (by decide) (by decide) range (by decide) (by decide) allowed
#print axioms periodic_remainder
#print axioms second_source_residues
end PellExponent
