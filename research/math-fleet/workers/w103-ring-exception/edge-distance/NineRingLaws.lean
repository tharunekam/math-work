import TranslationCycles

/-! Ring arithmetic on translated triples, using only Lean's core
commutative ring interface and a numbering of the nine elements. -/
namespace Ramsey552.NineRingLaws
open Lean.Grind TranslationBlocks TranslationCycles

structure Numbering (R : Type u) where
  value : Fin 9→R
  index : R→Fin 9
  left : ∀ i,index (value i)=i
  right : ∀ x,value (index x)=x

variable {R : Type u} [CommRing R]

omit [CommRing R] in
private theorem value_inj (N : Numbering R) {i j:Fin 9} (eq:N.value i=N.value j) : i=j :=
  (N.left i).symm.trans ((congrArg N.index eq).trans (N.left j))

def nval (n:Nat) : R := @OfNat.ofNat R n (Semiring.ofNat n)

private theorem succ_val (n:Nat) : nval (R:=R) (n+1)=nval n+1 := Semiring.ofNat_succ _

private def sum : List R→R
  | [] => 0
  | x::xs => x+sum xs

private theorem sum_perm {xs ys:List R} (perm:xs.Perm ys) : sum xs=sum ys := by
  induction perm with
  | nil => rfl
  | cons x h ih => exact congrArg (x+·) ih
  | swap x y l => simp only [sum];grind
  | trans h k ih jh => exact ih.trans jh

private theorem sum_shift (xs : List R) :
    sum (xs.map (fun x=>x+1))=sum xs+nval xs.length := by
  induction xs with
  | nil => change (0:R)=0+0;grind
  | cons x xs ih =>
    simp only [List.map_cons,sum,List.length_cons,succ_val,ih]
    grind

/-- Sum the permutation x↦x+1 of the nine ring elements to get 9=0. -/
theorem nine_zero (N : Numbering R) : (9:R)=0 := by
  let xs:=(List.finRange 9).map N.value
  have nd : xs.Nodup := List.pairwise_map.mpr ((List.nodup_finRange 9).imp (fun h eq=>h (value_inj N eq)))
  have full (x:R) : x∈xs := List.mem_map.mpr ⟨N.index x,List.mem_finRange _,N.right x⟩
  have shift_inj {a b:R} (h:a+1=b+1) : a=b := by grind
  have ns : (xs.map (fun x=>x+1)).Nodup := List.pairwise_map.mpr (nd.imp (fun h eq=>h (shift_inj eq)))
  have perm := (List.perm_ext_iff_of_nodup ns nd).mpr (fun x=>Iff.intro (fun _=>full _) (fun _=>
    List.mem_map.mpr ⟨x-1,full _,by grind⟩))
  have equal:sum xs=sum xs+nval xs.length := (sum_perm perm).symm.trans (sum_shift xs)
  have len:xs.length=9 := by simp [xs]
  rw [len] at equal
  change sum xs=sum xs+(9:R) at equal
  grind

private theorem nontrivial (N : Numbering R) : (1:R)≠0 := by
  intro bad
  have collapse (x:R) : x=0 := by
    calc
      x=x*1 := by grind
      _=x*0 := congrArg (x*·) bad
      _=0 := by grind
  have impossible : (0:Fin 9)=1 := value_inj N ((collapse _).trans (collapse _).symm)
  exact (by decide : (0:Fin 9)≠1) impossible

private theorem three_values : ∀ a : Fin 3,a=0 ∨ a=1 ∨ a=2 := by decide
private theorem nine_values : ∀ a : Fin 9,
    a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by decide

private theorem shift_value (a : Fin 3) (x:R) : move (·+1) a x=x+nval a.val := by
  rcases three_values a with rfl|rfl|rfl
  · change x=x+0;grind
  · rfl
  · change x+1+1=x+2;grind

private theorem add_val (a b : Nat) : nval (R:=R) (a+b)=nval a+nval b := by
  induction b with
  | zero => change nval a=nval (R:=R) a+0;grind
  | succ b ih => rw [Nat.add_succ,succ_val,succ_val,ih];grind

private theorem three_of_gap (nine : (9:R)=0) {d : R} (zero:d=0)
    (u v:R) (identity : (3:R)=9*u+d*v) : (3:R)=0 := by
  rw [identity,nine,zero]
  grind

private theorem small_gap (nine:(9:R)=0) (d:Fin 9) (nonzero:d≠0) (gap:nval (R:=R) d.val=0) : (3:R)=0 := by
  rcases nine_values d with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact False.elim (nonzero rfl)
  · change (1:R)=0 at gap
    exact three_of_gap nine gap (0) (3) (by grind)
  · change (2:R)=0 at gap
    exact three_of_gap nine gap (1) (-3) (by grind)
  · change (3:R)=0 at gap
    exact three_of_gap nine gap (0) (1) (by grind)
  · change (4:R)=0 at gap
    exact three_of_gap nine gap (-1) (3) (by grind)
  · change (5:R)=0 at gap
    exact three_of_gap nine gap (2) (-3) (by grind)
  · change (6:R)=0 at gap
    exact three_of_gap nine gap (1) (-1) (by grind)
  · change (7:R)=0 at gap
    exact three_of_gap nine gap (-2) (3) (by grind)
  · change (8:R)=0 at gap
    exact three_of_gap nine gap (3) (-3) (by grind)

private theorem ordered_distinct (nine:(9:R)=0) (three:(3:R)≠0) (i j:Fin 9) (lt:i.val<j.val) :
    nval i.val≠nval (R:=R) j.val := by
  intro eq
  let d:Fin 9:=⟨j.val-i.val,by have:=j.isLt;omega⟩
  have nz:d≠0 := by
    intro h
    have:=congrArg Fin.val h
    change j.val-i.val=0 at this
    omega
  have split:i.val+d.val=j.val := by change i.val+(j.val-i.val)=j.val;omega
  have total:=add_val (R:=R) i.val d.val
  rw [split,←eq] at total
  exact three (small_gap nine d nz (by grind))

private theorem cast_inj (nine:(9:R)=0) (three:(3:R)≠0) (i j:Fin 9) (eq:nval i.val=nval (R:=R) j.val) : i=j := by
  by_cases lt:i.val<j.val
  · exact False.elim (ordered_distinct nine three i j lt eq)
  by_cases gt:j.val<i.val
  · exact False.elim (ordered_distinct nine three j i gt eq.symm)
  apply Fin.ext
  omega

/-- Three consecutive triples label every element of the ring injectively. -/
theorem partition (N:Numbering R) :
    ∃ base:Fin 3→R, ∀ i j:Fin 9,base (part i)+nval (digit i).val=base (part j)+nval (digit j).val→i=j := by
  have nine:=nine_zero N
  by_cases three:(3:R)=0
  · let f (i:Fin 9):=N.index (N.value i+1)
    have step (i:Fin 9) : N.value (f i)=N.value i+1 := N.right _
    have per (i:Fin 9) : f (f (f i))=i := by
      apply value_inj N
      rw [step,step,step]
      grind
    have free (i:Fin 9) : f i≠i := by
      intro eq
      have h:=step i
      rw [eq] at h
      exact nontrivial N (by grind)
    obtain ⟨b,inj⟩:=period_three f per free
    have mv (a:Fin 3) (x:Fin 9) : N.value (move f a x)=N.value x+nval a.val := by
      rcases three_values a with rfl|rfl|rfl
      · change N.value x=N.value x+0;grind
      · exact step x
      · change N.value (f (f x))=N.value x+2;rw [step,step];grind
    refine ⟨fun a=>N.value (b a),?_⟩
    intro i j eq
    apply inj i j
    apply value_inj N
    rw [mv,mv];exact eq
  · let seq (i:Fin 9):R:=nval i.val
    have step (i j:Fin 9) (hj:j.val=i.val+1) : seq i+1=seq j := by
      change nval i.val+1=nval (R:=R) j.val
      rw [hj,succ_val]
    obtain ⟨b,inj⟩:=period_nine (·+1) seq (cast_inj nine three) step
    refine ⟨b,?_⟩
    intro i j eq
    apply inj i j
    rw [shift_value,shift_value]
    exact eq

#print axioms nine_zero
#print axioms partition
end Ramsey552.NineRingLaws
