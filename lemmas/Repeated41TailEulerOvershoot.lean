import Repeated41TailRows

namespace Repeated41TailEulerOvershoot

def numerator (s : List Nat) := (s.map (·+1)).prod

private theorem remove_subset (xs ys : List Nat) (h : xs.Nodup) (inc : xs ⊆ ys) :
    ∃ extra, ys.Perm (xs++extra) := by
  induction xs generalizing ys with
  | nil => exact ⟨ys,by simp⟩
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp h
    have hx : x∈ys := inc (by simp)
    obtain ⟨extra,p⟩ := ih (ys.erase x) nd (by
      intro z hz
      have ne : z≠x := fun e => fresh (e ▸ hz)
      exact (List.mem_erase_of_ne ne).mpr (inc (List.mem_cons_of_mem _ hz)))
    exact ⟨extra,(List.perm_cons_erase hx).trans (List.Perm.cons _ p)⟩

private theorem prod_perm {xs ys : List Nat} (h:xs.Perm ys) : xs.prod=ys.prod := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (a*·) ih
  | swap a b rem => simp [Nat.mul_left_comm]
  | trans _ _ h1 h2 => exact h1.trans h2

private theorem base_le (xs : List Nat) : xs.prod ≤ numerator xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a t ih => exact Nat.mul_le_mul (Nat.le_succ _) ih

/-- A fixed list of ordinary primes whose Euler factors already exceed two
is incompatible with the unitary balance, irrespective of all other primes. -/
theorem excess {u v : Nat} (hu : 0<u) (hv : 0<v) (V K : List Nat)
    (pos : ∀ q∈V, 0<q) (nd : K.Nodup) (sub : K ⊆ V) (over : 2*K.prod < numerator K)
    (bal : (u+1)*(v+1)*numerator V = 2*u*v*V.prod) : False := by
  obtain ⟨X,perm⟩ := remove_subset K V nd sub
  have hp : V.prod=K.prod*X.prod := (prod_perm perm).trans List.prod_append
  have hn : numerator V=numerator K*numerator X := by
    unfold numerator
    rw [prod_perm (perm.map (·+1)),List.map_append,List.prod_append]
  have xp : 0<X.prod := List.prod_pos_iff_forall_pos_nat.mpr (fun x hx =>
    pos x (perm.mem_iff.mpr (List.mem_append_right _ hx)))
  have small := Nat.mul_lt_mul_of_pos_right over (Nat.mul_pos (Nat.mul_pos hu hv) xp)
  have big := Nat.mul_le_mul_left (numerator K)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ u) (Nat.le_succ v)) (base_le X))
  rw [hp,hn] at bal
  have impossible : (2*K.prod)*(u*v*X.prod)=numerator K*((u+1)*(v+1)*numerator X) := calc
    _ = 2*u*v*(K.prod*X.prod) := by ac_rfl
    _ = (u+1)*(v+1)*(numerator K*numerator X) := bal.symm
    _ = _ := by ac_rfl
  exact (Nat.not_lt_of_ge (Nat.le_of_eq impossible.symm)) (Nat.lt_of_lt_of_le small big)

def fixed : List Nat := [3,5,7,13,127,163,1303,3301,3361,8191]

/-- The only survivor of the binary-period sieve through one trillion
forces three ordinary factors whose Euler product is too large. -/
theorem exclude_4434496357 {u v : Nat} (hu : 0<u) (hv : 0<v) (V : List Nat)
    (pos : ∀ q∈V, 0<q) (inc : fixed ⊆ V)
    (child : ∀ p∈V, ∀ q, Repeated41TailRows.PrimeDivisors q → q≠2 → q≠41 → q∣p+1 → q∈V)
    (bal : (u+1)*(v+1)*numerator V = 2*u*v*V.prod) : 4434496357 ∉ V := by
  intro h
  have ha := child 4434496357 h 52813 (Repeated41TailRows.trialPrime_sound (by decide +kernel))
    (by decide) (by decide) (by decide +kernel)
  have hb := child 4434496357 h 41983 (Repeated41TailRows.trialPrime_sound (by decide +kernel))
    (by decide) (by decide) (by decide +kernel)
  have hc := child 52813 ha 26407 (Repeated41TailRows.trialPrime_sound (by decide +kernel))
    (by decide) (by decide) (by decide +kernel)
  let K := 4434496357::52813::41983::26407::fixed
  apply excess hu hv V K pos (by decide +kernel) _ (by decide +kernel) bal
  intro q hq
  change q∈4434496357::52813::41983::26407::fixed at hq
  simp only [List.mem_cons] at hq
  rcases hq with rfl | rfl | rfl | rfl | qf
  · exact h
  · exact ha
  · exact hb
  · exact hc
  · exact inc qf

end Repeated41TailEulerOvershoot
