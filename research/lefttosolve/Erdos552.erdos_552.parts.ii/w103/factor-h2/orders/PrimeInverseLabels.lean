import PrimeFiber

/-! Inverse pairs in the nonzero residue classes of a prime, using Euclid's lemma. -/
namespace Ramsey552.PrimeInverseLabels
open Ramsey552.PrimeFiber

def IsPair {p : Nat} (a b : Fin p) : Prop := (p:Int) ∣ (a.val:Int)*b.val-1

private theorem same_label {p x y : Nat} (hx : x<p) (hy : y<p)
    (d : (p:Int) ∣ (x:Int)-y) : x=y := by
  have e := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd d)
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at e
  omega

private theorem cancel {p : Nat} (prime : PrimeRuler.PrimeDivisor p)
    {a b c : Fin p} (nonzero : a.val≠0)
    (div : (p:Int)∣(a.val:Int)*((b.val:Int)-c.val)) : b=c := by
  rcases prime _ _ div with da|dbc
  · have := Int.le_of_dvd (by omega : 0<(a.val:Int)) da
    have := a.isLt
    omega
  · exact Fin.ext (same_label b.isLt c.isLt dbc)

def mul {p : Nat} (pos : 0<p) (a b : Fin p) : Fin p := residue pos ((a.val:Int)*b.val)

private theorem residueValue {p : Nat} (pos : 0<p) (z : Int) :
    ((residue pos z).val : Int) = z%p := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

private theorem mul_rep {p : Nat} (pos : 0<p) (a b : Fin p) :
    ((mul pos a b).val:Int) = ((a.val:Int)*b.val)%p := by
  exact residueValue pos ((a.val:Int)*(b.val:Int))

private theorem mul_injective {p : Nat} (pos : 0<p) (prime : PrimeRuler.PrimeDivisor p)
    (a : Fin p) (nonzero : a.val≠0) {b c : Fin p} (e : mul pos a b=mul pos a c) : b=c := by
  have eq : ((a.val:Int)*b.val)%p=((a.val:Int)*c.val)%p := by
    rw [←mul_rep pos a b,←mul_rep pos a c,e]
  apply cancel prime nonzero
  rw [Int.mul_sub]
  exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq)

private theorem onto {p : Nat} (f : Fin p → Fin p) (inj : ∀ {x y}, f x=f y → x=y)
    (u : Fin p) : ∃ x,f x=u := by
  classical
  apply Classical.byContradiction
  intro absent
  have missing : u∉(List.finRange p).map f := by
    rintro h;obtain ⟨x,_,hx⟩ := List.mem_map.mp h;exact absent ⟨x,hx⟩
  have distinct : ((List.finRange p).map f).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun ne eq => ne (inj eq)))
  have bounds := (List.nodup_cons.mpr ⟨missing,distinct⟩).length_le_of_subset
    (l₂:=List.finRange p) (fun {_} _ => List.mem_finRange _)
  simp at bounds
  omega

private theorem pair_exists {p : Nat} (big : 1<p) (prime : PrimeRuler.PrimeDivisor p)
    {a : Fin p} (nonzero : a.val≠0) : ∃ b,IsPair a b := by
  let u : Fin p := ⟨1,big⟩
  have pos : 0<p := by omega
  obtain ⟨b,e⟩ := onto (mul pos a) (mul_injective pos prime a nonzero) u
  have val : ((a.val:Int)*b.val)%p=(1:Int)%p := by
    rw [←mul_rep pos a b,e,Int.emod_eq_of_lt (by omega) (by omega)];rfl
  exact ⟨b,Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp val)⟩

private theorem pair_unique {p : Nat} (prime : PrimeRuler.PrimeDivisor p)
    {a b c : Fin p} (nonzero : a.val≠0) (hb : IsPair a b) (hc : IsPair a c) : b=c := by
  obtain ⟨q,hq⟩ := hb;obtain ⟨r,hr⟩ := hc
  apply cancel prime nonzero
  refine ⟨q-r,?_⟩
  rw [Int.mul_sub,Int.mul_sub];omega

private theorem pair_sym {p : Nat} {a b : Fin p} (h : IsPair a b) : IsPair b a := by
  unfold IsPair at *;rwa [Int.mul_comm (b.val:Int)]

noncomputable def inverse {p : Nat} (big : 1<p) (prime : PrimeRuler.PrimeDivisor p) (a : Fin p) : Fin p :=
  if h : a.val=0 then a else Classical.choose (pair_exists big prime h)

theorem inverse_pair {p : Nat} (big : 1<p) (prime : PrimeRuler.PrimeDivisor p)
    {a : Fin p} (nz : a.val≠0) : IsPair a (inverse big prime a) := by
  simp only [inverse,dif_neg nz]
  exact Classical.choose_spec (pair_exists big prime nz)

private theorem inverse_nonzero {p : Nat} (big : 1<p) (prime : PrimeRuler.PrimeDivisor p)
    {a : Fin p} (nz : a.val≠0) : (inverse big prime a).val≠0 := by
  intro eq
  have h := inverse_pair big prime nz
  unfold IsPair at h
  rw [eq] at h
  have one : (p:Int) ∣ (1:Int) := by simpa using h
  have := Int.le_of_dvd (by decide : (0:Int)<1) one
  omega

theorem inverse_inverse {p : Nat} (big : 1<p) (prime : PrimeRuler.PrimeDivisor p)
    (a : Fin p) : inverse big prime (inverse big prime a)=a := by
  by_cases nz : a.val=0
  · simp [inverse,nz]
  · exact pair_unique prime (inverse_nonzero big prime nz) (inverse_pair big prime (inverse_nonzero big prime nz))
      (pair_sym (inverse_pair big prime nz))

theorem fixed {p : Nat} (big : 1<p) (prime : PrimeRuler.PrimeDivisor p)
    {a : Fin p} (fixed : inverse big prime a=a) : a.val=0 ∨ a.val=1 ∨ a.val=p-1 := by
  by_cases nz : a.val=0
  · exact Or.inl nz
  · have h := inverse_pair big prime nz
    rw [fixed] at h
    have div : (p:Int)∣((a.val:Int)-1)*((a.val:Int)+1) := by
      obtain ⟨n,hn⟩ := h
      exact ⟨n,by grind⟩
    rcases prime _ _ div with lo|hi
    · exact Or.inr (Or.inl (same_label a.isLt big (by simpa using lo)))
    · have ha := a.isLt
      have hpos : 0<(a.val:Int)+1 := by omega
      have := Int.le_of_dvd hpos hi
      exact Or.inr (Or.inr (by omega))


private theorem exceptional {p : Nat} (big : 1<p) (prime : PrimeRuler.PrimeDivisor p)
    {a : Fin p} (e : a.val=0 ∨ a.val=1 ∨ a.val=p-1) : inverse big prime a=a := by
  rcases e with zero|one|minus
  · simp [inverse,zero]
  · have nz : a.val≠0 := by omega
    apply pair_unique prime nz (inverse_pair big prime nz)
    simp [IsPair,one]
  · have nz : a.val≠0 := by omega
    apply pair_unique prime nz (inverse_pair big prime nz)
    refine ⟨(p:Int)-2,?_⟩
    have n : (a.val:Int)=(p:Int)-1 := by omega
    rw [n];grind

private def paired {X : Type} (inv : X→X) : List X → List X
  | [] => []
  | a::xs => a::inv a::paired inv xs

private theorem paired_len {X : Type} (inv : X→X) (xs : List X) :
    (paired inv xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [paired,ih];omega

private theorem paired_mem {X : Type} (inv : X→X) (xs : List X) (u : X) :
    u∈paired inv xs ↔ u∈xs ∨ ∃ a∈xs, inv a=u := by
  induction xs with
  | nil => simp [paired]
  | cons x xs ih => simp only [paired,List.mem_cons,ih];grind

private theorem paired_distinct {X : Type} (inv : X→X) (inj : ∀ {a b},inv a=inv b→a=b)
    (xs : List X) (nd : xs.Nodup) (apart : ∀ a∈xs, ∀ b∈xs, a≠inv b) :
    (paired inv xs).Nodup := by
  induction xs with
  | nil => simp [paired]
  | cons x xs ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    have small := ih nd (fun a ha b hb => apart a (by simp [ha]) b (by simp [hb]))
    simp only [paired,List.nodup_cons,List.mem_cons]
    refine ⟨?_,?_,small⟩
    · rintro (fix|belong)
      · exact apart x (by simp) x (by simp) fix
      · rcases (paired_mem inv xs x).mp belong with h|⟨a,ha,eq⟩
        · exact out h
        · exact apart x (by simp) a (by simp [ha]) eq.symm
    · intro belong
      rcases (paired_mem inv xs _).mp belong with ha|⟨a,ha,eq⟩
      · exact apart (inv x) (by simp [ha]) x (by simp) rfl
      · exact out (inj eq ▸ ha)

private theorem consecutive {p : Nat} (inv : Fin p→Fin p) (xs tail : List (Fin p))
    (good : ∀ a∈xs,IsPair a (inv a)) (n : Nat) (bound : n<xs.length) :
    IsPair ((paired inv xs++tail)[2*n]'(by simp [paired_len];omega))
      ((paired inv xs++tail)[2*n+1]'(by simp [paired_len];omega)) := by
  induction xs generalizing n with
  | nil => simp at bound
  | cons x xs recur =>
    cases n with
    | zero => simpa [paired] using good x (by simp)
    | succ n =>
      have small : n < xs.length := by simpa using bound
      simpa [paired,Nat.mul_succ,Nat.add_assoc] using
        recur (fun a ha => good a (by simp [ha])) n small

private theorem get_inj {X : Type} (xs : List X) (nd : xs.Nodup) {i j : Nat}
    (hi : i<xs.length) (hj : j<xs.length) (eq : xs[i]=xs[j]) : i=j := by
  have pw := List.pairwise_iff_getElem.mp nd
  by_cases small : i<j
  · exact (pw i j hi hj small eq).elim
  by_cases large : j<i
  · exact (pw j i hj hi large eq.symm).elim
  omega

/-- Order t distinct nonzero classes with an inverse pair at positions 2i and 2i+1. -/
theorem labeling {k t p : Nat} (odd : p%2=1) (big : 2<p) (prime : PrimeRuler.PrimeDivisor p)
    (even : k%2=0) (room : k<t) (cap : t<p) :
    ∃ L : Fin t→Fin p, (∀ x y,L x=L y→x=y) ∧ (∀ x,(L x).val≠0) ∧
      ∀ i : Fin (k/2), IsPair
        (L ⟨2*i.val,by have := i.isLt;omega⟩) (L ⟨2*i.val+1,by have := i.isLt;omega⟩) := by
  classical
  let bigger : 1<p := by omega
  let inv := inverse bigger prime
  have ti (a : Fin p) : inv (inv a)=a := inverse_inverse bigger prime a
  have inj {a b : Fin p} (eq : inv a=inv b) : a=b := by
    simpa only [ti] using congrArg inv eq
  let xs := (List.finRange p).filter (fun a => decide (a.val < (inv a).val))
  have test (a : Fin p) : a∈xs ↔ a.val<(inv a).val := by simp [xs,List.mem_finRange]
  have apart (a : Fin p) (ha : a∈xs) (b : Fin p) (hb : b∈xs) : a≠inv b := by
    rintro rfl
    have one := (test _).mp ha; have two := (test _).mp hb
    rw [ti] at one; omega
  let core := paired inv xs
  have core_nd : core.Nodup :=
    paired_distinct inv inj xs (List.Pairwise.filter _ (List.nodup_finRange p)) apart
  have moving {a : Fin p} (h : a∈core) : inv a≠a := by
    rcases (paired_mem inv xs a).mp h with ha|⟨b,hb,rfl⟩
    · exact fun eq => apart a ha a ha eq.symm
    · rw [ti];exact apart b hb b hb
  have regular {a : Fin p} (h : a∈core) : a.val≠0 ∧ a.val≠1 ∧ a.val≠p-1 :=
    ⟨fun e => moving h (exceptional bigger prime (.inl e)),
     fun e => moving h (exceptional bigger prime (.inr (.inl e))),
     fun e => moving h (exceptional bigger prime (.inr (.inr e)))⟩
  let zero : Fin p := ⟨0,by omega⟩
  let one : Fin p := ⟨1,by omega⟩
  let minus : Fin p := ⟨p-1,by omega⟩
  let entries := core++[one,minus]
  have tail_nd : [one,minus].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,and_true]
    refine ⟨?_,by simp⟩
    intro e
    have eq := congrArg Fin.val e
    dsimp only [one,minus] at eq
    omega
  have nd : entries.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨core_nd,tail_nd,?_⟩
    intro a ha b hm eq
    subst b
    rcases (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hm : a=one ∨ a=minus) with rfl|rfl
    · exact (regular ha).2.1 rfl
    · exact (regular ha).2.2 rfl
  have cover : List.finRange p ⊆ zero::entries := by
    intro a _
    by_cases small : a.val<(inv a).val
    · have h := (paired_mem inv xs a).mpr (.inl ((test _).mpr small))
      simp [entries,core,h]
    by_cases large : (inv a).val<a.val
    · have good : inv a∈xs := (test _).mpr (by rwa [ti])
      have h := (paired_mem inv xs a).mpr (.inr ⟨inv a,good,ti a⟩)
      simp [entries,core,h]
    have same : inv a=a := Fin.ext (by omega)
    rcases fixed bigger prime same with z|o|m
    · have eq : a=zero := Fin.ext z;simp [eq]
    · have eq : a=one := Fin.ext o;simp [eq,entries]
    · have eq : a=minus := Fin.ext m;simp [eq,entries]
  have len := (List.nodup_finRange p).length_le_of_subset cover
  simp only [List.length_finRange,List.length_cons] at len
  have count : entries.length=2*xs.length+2 := by simp [entries,core,paired_len]
  let L := fun i : Fin t => entries[i.val]'(by have := i.isLt;omega)
  refine ⟨L,?_,?_,?_⟩
  · intro x y e;apply Fin.ext;exact get_inj _ nd _ _ e
  · intro x
    have h : L x∈entries := List.getElem_mem _
    rcases List.mem_append.mp h with h|h
    · exact (regular h).1
    · rcases (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using h : L x=one ∨ L x=minus) with e|e
      · rw [e];simp [one]
      · rw [e];dsimp only [minus];omega
  · intro i
    have hi := i.isLt
    have good (a : Fin p) (ha : a∈xs) : IsPair a (inv a) :=
      inverse_pair bigger prime (regular ((paired_mem inv xs a).mpr (.inl ha))).1
    exact consecutive inv xs [one,minus] good i.val (by omega)

#print axioms inverse_inverse
#print axioms labeling
end Ramsey552.PrimeInverseLabels
