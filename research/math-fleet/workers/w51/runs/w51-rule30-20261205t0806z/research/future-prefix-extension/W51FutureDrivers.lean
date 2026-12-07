import W51FutureObservations
import W51IsolatedOccupancy
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

namespace W51.FutureDrivers
open W51.FutureObservations (Row extend sample)
open W51.IsolatedOccupancy (split join join_split time_mod)
open W51.ForcedHalf (simulate)

def FutureGood {n h : Nat} (p : Nat) (u : Row n) (a : Row h) :=
  ∀ w : Nat → Bool, (∀ t,w (t+p)=w t) → (∃ t,w t=true) →
    ∃ i : Fin h, w (n+i.val)=true ∧ sample w u a i=w (n+i.val+1)

private def phase {p : Nat} (hp : 0<p) (t : Nat) : Fin p := ⟨t%p,Nat.mod_lt _ hp⟩
private def next {p : Nat} (r : Fin p) : Fin p := phase (by have h := r.isLt; omega) (r.val+1)
def word {p : Nat} (hp : 0<p) (z : Fin p → Bool) (t : Nat) := z (phase hp t)

private theorem clock {p : Nat} (w : Nat → Bool) (period : ∀ t,w (t+p)=w t) (t : Nat) :
    w t=w (t%p) := by
  have multi (i k : Nat) : w (i+p*k)=w i := by
    induction k with
    | zero => rw [Nat.mul_zero,Nat.add_zero]
    | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,period,ih]
  simpa only [Nat.mod_add_div] using multi (t%p) (t/p)

private abbrev Slots (m p : Nat) := Fin p → Option (Fin m → Bool)

private def allFree {m p : Nat} (a : Row (m*p)) : Slots m p :=
  fun r => some (split a r)

private def letters {m p : Nat} (t : Slots m p) (r : Fin p) := (t r).isNone

private def readings {m p : Nat} (t : Slots m p) (r : Fin p) (i : Fin m) :=
  match t r with
  | none => !(letters t (next r))
  | some cells => cells i

private def writeTable {k m p : Nat} (pos : 0<p) (u : Row (k*p)) (a : Row (m*p))
    (z : Fin p → Bool) : Slots m p :=
  fun r => if z r then none else some (split (sample (word pos z) u a) r)

private theorem spell {k m p : Nat} (pos : 0<p) (u : Row (k*p)) (a : Row (m*p))
    (z : Fin p → Bool) : letters (writeTable pos u a z)=z := by
  funext r
  cases e : z r <;> simp [letters,writeTable,e]

private def Accounts {k m p : Nat} (pos : 0<p) (u : Row (k*p)) (a : Row (m*p)) (t : Slots m p) :=
  (∃ r : Fin p, t r=none) ∧
    sample (word pos (letters t)) u a=join (readings t)

private theorem capture {k m p : Nat} (pos : 0<p) (u : Row (k*p)) (a : Row (m*p))
    (bad : ¬FutureGood p u a) : ∃ t : Slots m p, Accounts pos u a t := by
  classical
  have witness : ∃ w : Nat → Bool,(∀ t,w (t+p)=w t) ∧ (∃ t,w t=true) ∧
      ¬(∃ i : Fin (m*p),w (k*p+i.val)=true ∧ sample w u a i=w (k*p+i.val+1)) := by
    by_contra absent
    apply bad
    intro w period nonempty
    by_contra safe
    exact absent ⟨w,period,nonempty,safe⟩
  obtain ⟨w,period,nonempty,safe⟩ := witness
  let z (r : Fin p) := w r.val
  have wd : word pos z=w := funext (fun t => (clock w period t).symm)
  let code := writeTable pos u a z
  have tags : letters code=z := spell pos u a z
  refine ⟨code,?_,?_⟩
  · obtain ⟨t,on⟩ := nonempty
    have black : z (phase pos t)=true := (clock w period t).symm.trans on
    exact ⟨phase pos t,by simp only [code,writeTable,black,if_true]⟩
  · have cells : readings code=split (sample w u a) := by
      funext r i
      let h : Fin (m*p) := finProdFinEquiv (i,r)
      have atPhase : phase pos (k*p+h.val)=r := by
        apply Fin.ext
        change (k*p+h.val)%p=r.val
        rw [Nat.mul_add_mod_self_right]
        exact time_mod r i
      have afterPhase : phase pos (k*p+h.val+1)=next r := by
        have successor (q : Nat) : phase pos (q+1)=next (phase pos q) := by
          apply Fin.ext
          change (q+1)%p=(q%p+1)%p
          rw [Nat.add_mod q 1 p,Nat.add_mod (q%p) 1 p,Nat.mod_mod]
        rw [successor,atPhase]
      have atTime : w (k*p+h.val)=z r := by rw [←wd]; exact congrArg z atPhase
      have after : w (k*p+h.val+1)=z (next r) := by rw [←wd]; exact congrArg z afterPhase
      cases on : z r with
      | false =>
        have step : code r=some (split (sample w u a) r) := by
          simp only [code,writeTable,on,Bool.false_eq_true,if_false,wd]
        rw [readings,step]
      | true =>
        have step : code r=none := by simp only [code,writeTable,on,if_true]
        have missed : sample w u a h≠z (next r) :=
          fun e => safe ⟨h,atTime.trans on,e.trans after.symm⟩
        rw [readings,step,tags]
        change (!z (next r))=sample w u a h
        cases seen : sample w u a h <;> cases bit : z (next r) <;> simp_all
    rw [tags,wd,cells,join_split]

private abbrev Bad {k m p : Nat} (u : Row (k*p)) := {a : Row (m*p) // ¬FutureGood p u a}

private noncomputable def packed {k m p : Nat} (pos : 0<p) (u : Row (k*p)) :
    Row (m*p) ⊕ Bad (k:=k) (m:=m) (p:=p) u → Slots m p
  | .inl a => allFree a
  | .inr b => Classical.choose (capture pos u b.val b.property)

private theorem injective {k m p : Nat} (pos : 0<p) (u : Row (k*p)) :
    Function.Injective (@packed k m p pos u) := by
  classical
  have own (b : Bad (k:=k) (m:=m) (p:=p) u) : Accounts pos u b.val (packed pos u (.inr b)) :=
    Classical.choose_spec (capture pos u b.val b.property)
  have disjoint (a : Row (m*p)) (b : Bad (k:=k) (m:=m) (p:=p) u) :
      packed pos u (.inl a)≠packed pos u (.inr b) := by
    intro same
    obtain ⟨r,tag⟩ := (own b).1
    rw [←same] at tag
    change some (split a r)=none at tag
    contradiction
  intro a b same
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      have cells : split x=split y := by
        funext r
        exact Option.some.inj (congrFun same r)
      exact congrArg Sum.inl ((join_split x).symm.trans ((congrArg join cells).trans (join_split y)))
    | inr y => exact False.elim (disjoint x y same)
  | inr x =>
    cases b with
    | inl y => exact False.elim (disjoint y x same.symm)
    | inr y =>
      have left := (own x).2
      have right := (own y).2
      rw [same] at left
      have eq := (W51.FutureObservations.bijective
        (word pos (letters (packed pos u (.inr y)))) u).1 (left.trans right.symm)
      exact congrArg Sum.inr (Subtype.ext eq)

private theorem row_card (m p : Nat) : Nat.card (Row (m*p))=(2^m)^p := by
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,pow_mul]

/-- Uniform bound for the number of bad extensions of each prescribed
aligned prefix. Each failure belongs to a nonempty periodic word. -/
theorem bad_extensions {k m p : Nat} (pos : 0<p) (u : Row (k*p)) :
    (2^m)^p+Nat.card {a : Row (m*p) // ¬FutureGood p u a}≤(2^m+1)^p := by
  classical
  have limited := Nat.card_le_card_of_injective (@packed k m p pos u) (injective pos u)
  have source : Nat.card (Row (m*p) ⊕ Bad (k:=k) (m:=m) (p:=p) u)=
      (2^m)^p+Nat.card (Bad (k:=k) (m:=m) (p:=p) u) := by
    rw [←row_card m p]
    simp only [Nat.card_eq_fintype_card,Fintype.card_sum]
  have target : Nat.card (Slots m p)=(2^m+1)^p := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_option,Fintype.card_bool,Fintype.card_fin]
  rwa [source,target] at limited

/-- A row paired with a phase word that it misses throughout the future
window. The all-white phase word is included and has one pair for each row. -/
abbrev Missed {k m p : Nat} (pos : 0<p) (u : Row (k*p)) :=
  {pair : (Fin p → Bool) × Row (m*p) //
    ∀ i : Fin (m*p),word pos pair.1 (k*p+i.val)=true →
      sample (word pos pair.1) u pair.2 i≠word pos pair.1 (k*p+i.val+1)}

private theorem in_phase {k m p : Nat} (pos : 0<p) (r : Fin p) (i : Fin m) :
    phase pos (k*p+(finProdFinEquiv (i,r)).val)=r := by
  apply Fin.ext
  change (k*p+(finProdFinEquiv (i,r)).val)%p=r.val
  rw [Nat.mul_add_mod_self_right]
  exact time_mod r i

private theorem plus_one {p : Nat} (pos : 0<p) (t : Nat) :
    phase pos (t+1)=next (phase pos t) := by
  apply Fin.ext
  change (t+1)%p=(t%p+1)%p
  rw [Nat.add_mod t 1 p,Nat.add_mod (t%p) 1 p,Nat.mod_mod]

private theorem paired {k m p : Nat} (pos : 0<p) (u : Row (k*p))
    (v : Missed (m:=m) pos u) :
    sample (word pos v.val.1) u v.val.2=join (readings (writeTable pos u v.val.2 v.val.1)) := by
  let z := v.val.1
  let a := v.val.2
  let code := writeTable pos u a z
  have tags : letters code=z := spell pos u a z
  have cells : readings code=split (sample (word pos z) u a) := by
    funext r i
    let h := finProdFinEquiv (i,r)
    have now : word pos z (k*p+h.val)=z r := congrArg z (in_phase pos r i)
    have later : word pos z (k*p+h.val+1)=z (next r) := by
      change z (phase pos (k*p+h.val+1))=z (next r)
      rw [plus_one,in_phase]
    cases active : z r with
    | false =>
      have codeAt : code r=some (split (sample (word pos z) u a) r) := by
        simp only [code,writeTable,active,Bool.false_eq_true,if_false]
      rw [readings,codeAt]
    | true =>
      have codeAt : code r=none := by simp only [code,writeTable,active,if_true]
      have gap : sample (word pos z) u a h≠z (next r) :=
        fun eq => v.property h (now.trans active) (eq.trans later.symm)
      rw [readings,codeAt,tags]
      change (!z (next r))=sample (word pos z) u a h
      cases seen : sample (word pos z) u a h <;> cases b : z (next r) <;> simp_all
  exact (join_split _).symm.trans (congrArg join cells.symm)

private noncomputable def decoder {k m p : Nat} (pos : 0<p) (u : Row (k*p)) (t : Slots m p) :
    Row (m*p) :=
  ((Equiv.ofBijective (sample (word pos (letters t)) u)
    (W51.FutureObservations.bijective (word pos (letters t)) u)).symm) (join (readings t))

private theorem decoded {k m p : Nat} (pos : 0<p) (u : Row (k*p)) (t : Slots m p) :
    sample (word pos (letters t)) u (decoder pos u t)=join (readings t) :=
  (Equiv.ofBijective (sample (word pos (letters t)) u)
    (W51.FutureObservations.bijective (word pos (letters t)) u)).apply_symm_apply _

private theorem invert {k m p : Nat} (pos : 0<p) (u : Row (k*p)) (t : Slots m p) :
    writeTable pos u (decoder pos u t) (letters t)=t := by
  funext r
  cases entry : t r with
  | none =>
    have on : letters t r=true := by simp [letters,entry]
    simp only [writeTable,on,if_true]
  | some cells =>
    have off : letters t r=false := by simp [letters,entry]
    simp only [writeTable,off,Bool.false_eq_true,if_false,decoded,W51.IsolatedOccupancy.split_join]
    apply congrArg some
    funext i
    rw [readings,entry]

private theorem decoder_misses {k m p : Nat} (pos : 0<p) (u : Row (k*p)) (t : Slots m p) :
    ∀ i : Fin (m*p),word pos (letters t) (k*p+i.val)=true →
      sample (word pos (letters t)) u (decoder pos u t) i≠word pos (letters t) (k*p+i.val+1) := by
  intro i black
  let b := finProdFinEquiv.symm i
  have eq : finProdFinEquiv (b.1,b.2)=i := finProdFinEquiv.apply_symm_apply i
  have ph : phase pos (k*p+i.val)=b.2 := by
    simpa only [eq] using (in_phase (k:=k) pos b.2 b.1)
  have mark : letters t b.2=true := by
    change letters t (phase pos (k*p+i.val))=true at black
    simpa only [ph] using black
  have entry : t b.2=none := by
    cases e : t b.2 <;> simp_all [letters]
  have later : word pos (letters t) (k*p+i.val+1)=letters t (next b.2) := by
    change letters t (phase pos (k*p+i.val+1))=letters t (next b.2)
    rw [plus_one,ph]
  rw [decoded,later]
  change readings t b.2 b.1≠letters t (next b.2)
  rw [readings,entry]
  cases letters t (next b.2) <;> decide

/-- Exact sum, with multiplicity, over all period-p words. Removing the
vacuous all-white word leaves exactly (2^m+1)^p−(2^m)^p missed pairs for
each prescribed prefix. -/
theorem exact_pairs {k m p : Nat} (pos : 0<p) (u : Row (k*p)) :
    Nat.card (Missed (m:=m) pos u)=(2^m+1)^p := by
  classical
  let e : Missed (m:=m) pos u ≃ Slots m p := {
    toFun := fun v => writeTable pos u v.val.2 v.val.1
    invFun := fun t => ⟨(letters t,decoder pos u t),decoder_misses pos u t⟩
    left_inv := by
      intro v
      apply Subtype.ext
      apply Prod.ext
      · exact spell pos u v.val.2 v.val.1
      · apply (W51.FutureObservations.bijective (word pos v.val.1) u).1
        have back := decoded pos u (writeTable pos u v.val.2 v.val.1)
        rw [spell] at back
        exact back.trans (paired pos u v).symm
    right_inv := invert pos u
  }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card]
  simp only [Fintype.card_fun,Fintype.card_option,Fintype.card_bool,Fintype.card_fin]

theorem power_increment (x n : Nat) :
    (x+1)^(n+1)≤x^(n+1)+(n+1)*(x+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have factor := Nat.mul_le_mul_left x ih
    have coeff := Nat.mul_le_mul_left ((n+1)*(x+1)^n) (Nat.le_succ x)
    calc
      (x+1)^(n+1+1) = x*(x+1)^(n+1)+(x+1)^(n+1) := by rw [pow_succ (x+1) (n+1)]; ring
      _ ≤ x*(x^(n+1)+(n+1)*(x+1)^n)+(x+1)^(n+1) := Nat.add_le_add_right factor _
      _ = x^(n+1+1)+(n+1)*(x+1)^n*x+(x+1)^(n+1) := by rw [pow_succ x (n+1)]; ring
      _ ≤ x^(n+1+1)+(n+1)*(x+1)^n*(x+1)+(x+1)^(n+1) :=
        Nat.add_le_add_right (Nat.add_le_add_left coeff _) _
      _ = x^(n+1+1)+(n+1+1)*(x+1)^(n+1) := by rw [pow_succ (x+1) n]; ring

private theorem strict_power (x p : Nat) (pos : 0<p) (room : 2*p≤x) :
    (x+1)^p<2*x^p := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p≠0)
  have upper := power_increment x k
  have factor : 2*(k+1)<x+1 := by omega
  have strict : 2*((k+1)*(x+1)^k)<(x+1)^(k+1) := by
    calc
      _ = (2*(k+1))*(x+1)^k := by ring
      _ < (x+1)*(x+1)^k := Nat.mul_lt_mul_of_pos_right factor (by positivity)
      _ = _ := by rw [pow_succ]; ring
  omega

/-- From every prescribed prefix of length kp, one common finite extension
hits each nonzero p-periodic driver during the following mp ticks, as soon
as 2^m≥2p. Each experiment starts at time zero from that same extension. -/
theorem extend_aligned {k m p : Nat} (pos : 0<p) (room : 2*p≤2^m) (u : Row (k*p)) :
    ∃ a : Row (m*p), FutureGood p u a := by
  classical
  by_contra missing
  have bad (a : Row (m*p)) : ¬FutureGood p u a := fun good => missing ⟨a,good⟩
  let f (a : Row (m*p)) : Bad (k:=k) (m:=m) (p:=p) u := ⟨a,bad a⟩
  have inject : Function.Injective f := fun _ _ eq => congrArg Subtype.val eq
  have all := Nat.card_le_card_of_injective f inject
  rw [row_card m p] at all
  have bound := bad_extensions (m:=m) pos u
  have strict := strict_power (2^m) p pos room
  omega

/-- Every initial pattern on n western sites has a finitely supported
extension that simultaneously witnesses all repeating nonzero words.
There are at most p alignment sites and mp additional western sites. -/
theorem arbitrary_prefix {n m p : Nat} (pos : 0<p) (room : 2*p≤2^m) (prefix : Row n) :
    ∃ (start : Nat) (v : Nat → Bool), n≤start ∧ start≤n+p ∧
      (∀ j : Fin n,v j.val=prefix j) ∧ (∀ j,start+m*p≤j → v j=false) ∧
      ∀ w : Nat → Bool,(∀ t,w (t+p)=w t) → (∃ t,w t=true) →
        ∃ t,start≤t ∧ t<start+m*p ∧ w t=true ∧ simulate w v t 0=w (t+1) := by
  let k := n/p+1
  have div := Nat.div_add_mod n p
  have rem := Nat.mod_lt n pos
  have work : k*p=p*(n/p)+p := by dsimp [k]; ring
  have cover : n≤k*p := by omega
  have slack : k*p≤n+p := by omega
  let fixed (j : Fin (k*p)) := if h : j.val<n then prefix ⟨j.val,h⟩ else false
  obtain ⟨ext,ready⟩ := extend_aligned (k:=k) (m:=m) pos room fixed
  refine ⟨k*p,extend fixed ext,cover,slack,?_,W51.FutureObservations.finite fixed ext,?_⟩
  · intro j
    have before : j.val<k*p := Nat.lt_of_lt_of_le j.isLt cover
    have keep := W51.FutureObservations.prefix fixed ext ⟨j.val,before⟩
    simpa only [fixed,dif_pos j.isLt] using keep
  · intro w periodic nonempty
    obtain ⟨i,on,win⟩ := ready w periodic nonempty
    exact ⟨k*p+i.val,by omega,by have bound := i.isLt; omega,on,win⟩

#print axioms power_increment
#print axioms bad_extensions
#print axioms exact_pairs
#print axioms extend_aligned
#print axioms arbitrary_prefix
end W51.FutureDrivers
