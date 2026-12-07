module
prelude
public import DigitExteriorPacking
public import Init.Data.List.Lemmas
public import Init.Data.Nat.Lemmas

@[expose] public section
namespace Erdos41.CanonicalDigitContexts
open DigitExteriorPacking

/-- Most significant digit first, with the empty prefix of value zero. -/
def value (base : Nat) : List Nat → Nat
  | [] => 0
  | d::ds => value base ds + d*base^ds.length

def Digits (base : Nat) (w : List Nat) : Prop := ∀ d∈w,d<base

def CanonicalPrefix : List Nat → Prop
  | [] => True
  | d::_ => 0<d

theorem append_value (base : Nat) (u v : List Nat) :
    value base (u++v)=value base v+(value base u)*base^v.length := by
  induction u with
  | nil => simp [value]
  | cons a t ih =>
    simp only [List.cons_append,value,List.length_append,Nat.pow_add,Nat.add_mul,ih,
      Nat.mul_assoc,Nat.add_assoc]

theorem bounded (base : Nat) (w : List Nat) (good : Digits base w) : value base w<base^w.length := by
  induction w with
  | nil => simp [value]
  | cons d ds ih =>
    have digit := good d (.head _)
    have tail := ih (fun x hx => good x (.tail _ hx))
    change value base ds + d*base^ds.length < base^(ds.length+1)
    rw [Nat.pow_succ,Nat.mul_comm (base^ds.length) base]
    have step := Nat.mul_le_mul_right (base^ds.length) (Nat.succ_le_of_lt digit)
    rw [Nat.succ_mul] at step
    omega

theorem eq_of_fixed_length (base : Nat) (hb : 0<base) (u v : List Nat)
    (gu : Digits base u) (gv : Digits base v) (len : u.length=v.length)
    (eq : value base u=value base v) : u=v := by
  induction u generalizing v with
  | nil =>
    have empty : v.length=0 := by simpa using len.symm
    exact (List.length_eq_zero_iff.mp empty).symm
  | cons d ds ih =>
    cases v with
    | nil => simp at len
    | cons e es =>
      have le : ds.length=es.length := Nat.succ.inj len
      have gd : Digits base ds := fun x hx => gu x (.tail _ hx)
      have ge : Digits base es := fun x hx => gv x (.tail _ hx)
      have bd := bounded base ds gd
      have be := bounded base es ge
      have pos : 0<base^es.length := Nat.pow_pos hb
      rw [le] at bd
      change value base ds+d*base^ds.length=value base es+e*base^es.length at eq
      rw [le] at eq
      have heads := congrArg (fun n : Nat => n/base^es.length) eq
      change (value base ds+d*base^es.length)/base^es.length =
        (value base es+e*base^es.length)/base^es.length at heads
      rw [Nat.add_mul_div_right _ _ pos,Nat.add_mul_div_right _ _ pos,
        Nat.div_eq_of_lt bd,Nat.div_eq_of_lt be,Nat.zero_add,Nat.zero_add] at heads
      subst e
      have same : value base ds=value base es := by omega
      exact congrArg (List.cons d) (ih es gd ge le same)

private theorem length_le (base : Nat) (hb : 0<base) (u v : List Nat)
    (cu : CanonicalPrefix u) (gv : Digits base v) (small : value base u≤value base v) :
    u.length≤v.length := by
  cases u with
  | nil => exact Nat.zero_le _
  | cons d ds =>
    change 0<d at cu
    change value base ds+d*base^ds.length≤value base v at small
    have min := Nat.mul_le_mul_right (base^ds.length) (Nat.succ_le_of_lt cu)
    rw [Nat.one_mul] at min
    have high := bounded base v gv
    by_cases late : v.length≤ds.length
    · have growth := Nat.pow_le_pow_right hb late
      omega
    · simpa only [List.length_cons] using (show ds.length+1≤v.length by omega)

theorem length_of_lt_power (base J : Nat) (hb : 0<base) (w : List Nat)
    (can : CanonicalPrefix w) (lt : value base w<base^J) : w.length≤J := by
  cases w with
  | nil => exact Nat.zero_le _
  | cons d ds =>
    change 0<d at can
    change value base ds+d*base^ds.length<base^J at lt
    have min := Nat.mul_le_mul_right (base^ds.length) (Nat.succ_le_of_lt can)
    rw [Nat.one_mul] at min
    by_cases late : J≤ds.length
    · have growth := Nat.pow_le_pow_right hb late
      omega
    · simpa only [List.length_cons] using (show ds.length+1≤J by omega)

theorem eq_of_canonical (base : Nat) (hb : 0<base) (u v : List Nat)
    (cu : CanonicalPrefix u) (cv : CanonicalPrefix v) (gu : Digits base u) (gv : Digits base v)
    (eq : value base u=value base v) : u=v :=
  eq_of_fixed_length base hb u v gu gv
    (Nat.le_antisymm (length_le base hb u v cu gv (Nat.le_of_eq eq))
      (length_le base hb v u cv gu (Nat.le_of_eq eq.symm))) eq

abbrev Context := List Nat × List Nat

def encode (base : Nat) (r : Context) : Exterior := (value base r.1,value base r.2)

/-- The arithmetic exterior previously used in the gap packing is exactly digit concatenation. -/
theorem insert_value (base : Nat) (u z v : List Nat) :
    value base ((u++z)++v)=insertWord (base^z.length) (base^v.length) (value base z) (encode base (u,v)) := by
  rw [append_value base (u++z) v,append_value base u z]
  simp only [insertWord,outside,encode,Nat.add_mul]
  omega

/-- For actual digit strings, two fixed interior fillings transmit one bounded-multiplicity
gap across all accepted canonical exteriors of the common trailing length. -/
theorem count {P : Nat → Prop} {g : Nat} (bound : GapMultiplicity P g)
    (base len : Nat) (hb : 0<base) (lo hi : List Nat) (sameLen : lo.length=hi.length)
    (ord : value base lo<value base hi) (rows : List Context) (distinct : rows.Nodup)
    (ok : ∀ r∈rows,CanonicalPrefix r.1 ∧ Digits base r.1 ∧ Digits base r.2 ∧
      r.2.length=len ∧ P (value base ((r.1++lo)++r.2)) ∧ P (value base ((r.1++hi)++r.2))) :
    rows.length≤g := by
  have unique : (rows.map (encode base)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ distinct
    intro r s hr hs ne same
    obtain ⟨cr,dr,sr,lr,_,_⟩ := ok r hr
    obtain ⟨cs,ds,ss,ls,_,_⟩ := ok s hs
    have pre : value base r.1=value base s.1 := congrArg Prod.fst same
    have tail : value base r.2=value base s.2 := congrArg Prod.snd same
    exact ne (Prod.ext (eq_of_canonical base hb _ _ cr cs dr ds pre)
      (eq_of_fixed_length base hb _ _ sr ss (lr.trans ls.symm) tail))
  have h := exterior_budget bound (base^lo.length) (base^len) (value base lo) (value base hi)
    (Nat.pow_pos hb) (Nat.pow_pos hb) ord (rows.map (encode base)) unique (by
      intro y hy
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hy
      obtain ⟨_,_,sr,lr,hlo,hhi⟩ := ok r hr
      have small := bounded base r.2 sr
      rw [lr] at small
      rw [insert_value,lr] at hlo
      rw [insert_value,lr,←sameLen] at hhi
      exact ⟨small,hlo,hhi⟩)
  simpa only [List.length_map] using h

end Erdos41.CanonicalDigitContexts
#print axioms Erdos41.CanonicalDigitContexts.append_value
#print axioms Erdos41.CanonicalDigitContexts.eq_of_fixed_length
#print axioms Erdos41.CanonicalDigitContexts.length_of_lt_power
#print axioms Erdos41.CanonicalDigitContexts.eq_of_canonical
#print axioms Erdos41.CanonicalDigitContexts.insert_value
#print axioms Erdos41.CanonicalDigitContexts.count
