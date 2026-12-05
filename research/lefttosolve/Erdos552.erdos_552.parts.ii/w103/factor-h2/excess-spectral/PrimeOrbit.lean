import PrimeResidue

/-! Counting nonfixed orbits for a prime cyclic action in the residue field. -/
namespace Ramsey552.PrimeOrbit
open Lean.Grind PivotTrace

variable {X : Type} {p : Nat} [NeZero p]

theorem sum_perm {U : Type} {l m : List U} (perm:l.Perm m) (w:U→Fin p) :
    total l w=total m w := by
  induction perm with
  | nil => rfl
  | cons x _ ih => simp only [total,ih]
  | swap x y t => simp only [total];grind +ring
  | trans _ _ a b => exact a.trans b

theorem sum_append {U : Type} (l m : List U) (w:U→Fin p) :
    total (l++m) w=total l w+total m w := by
  induction l with
  | nil => simp only [List.nil_append,total];grind +ring
  | cons x l ih => simp only [List.cons_append,total,ih];grind +ring

theorem sum_map {U V : Type} (l:List U) (f:U→V) (w:V→Fin p) :
    total (l.map f) w=total l (fun i=>w (f i)) := by
  induction l with
  | nil => rfl
  | cons x t ih => simp [total,ih]

theorem sum_constant {U : Type} (l:List U) (c:Fin p) :
    total l (fun _=>c)=(OfNat.ofNat l.length:Fin p)*c := by
  induction l with
  | nil => change 0=0*c;grind +ring
  | cons a l ih =>
    change c+total l _=(OfNat.ofNat (l.length+1):Fin p)*c
    rw [ih,Lean.Grind.Fin.ofNat_succ];grind +ring

theorem fixed_or_injective (big:1<p) (prime:PrimeRuler.PrimeDivisor p)
    (g:Fin p→X→X) (g0:∀x,g 0 x=x) (ga:∀i j x,g (i+j) x=g i (g j x)) (x:X) :
    (∀i,g i x=x) ∨ ∀i j,g i x=g j x→i=j := by
  classical
  by_cases stable:∀i,g i x=x
  · exact Or.inl stable
  right;intro i j eq
  apply Classical.byContradiction;intro ne
  have fix : g (i-j) x=x := by
    have hi: -j+i=i-j := by grind +ring
    have hz: -j+j=0 := by grind +ring
    rw [←hi,ga,eq,←ga,hz,g0]
  obtain ⟨u,inv⟩:=PrimeResidue.unit big prime (i-j) (by intro e;apply ne;grind +ring)
  apply stable
  have times (n:Nat) : g ((OfNat.ofNat n:Fin p)*(i-j)) x=x := by
    induction n with
    | zero => rw [show (0:Fin p)*(i-j)=0 by grind +ring,g0]
    | succ n ih =>
      rw [Lean.Grind.Fin.ofNat_succ]
      have exp : ((OfNat.ofNat n:Fin p)+1)*(i-j)=OfNat.ofNat n*(i-j)+(i-j) := by grind +ring
      rw [exp,ga,fix,ih]
  intro a
  let z:=a*u
  have zval : (OfNat.ofNat z.val:Fin p)=z := Fin.ext (Nat.mod_eq_of_lt z.isLt)
  have e:=times z.val
  rw [zval,show z*(i-j)=a by dsimp [z];grind +ring] at e
  exact e

/-- A rotation-invariant residue weight vanishing on all fixed points sums to zero. -/
theorem vanishes [DecidableEq X] (big:1<p) (prime:PrimeRuler.PrimeDivisor p)
    (g:Fin p→X→X) (g0:∀x,g 0 x=x) (ga:∀i j x,g (i+j) x=g i (g j x))
    (w:X→Fin p) (invariant:∀i x,w (g i x)=w x) (fixed:∀x,(∀i,g i x=x)→w x=0)
    (domain:List X) (nd:domain.Nodup) (closed:∀x,x∈domain→∀i,g i x∈domain) : total domain w=0 := by
  classical
  let rec peel (xs:List X) (nd:xs.Nodup) (closed:∀x,x∈xs→∀i,g i x∈xs) : total xs w=0 := by
    by_cases empty:xs=[]
    · subst xs;rfl
    obtain ⟨x,inx⟩:=List.exists_mem_of_ne_nil xs empty
    let family:=fun i=>g i x
    let whole:=(List.finRange p).map family
    have wm (y:X) : y∈whole ↔ ∃i,g i x=y := by simp [whole,family]
    let rem:=xs.filter (fun y=>decide (y∉whole))
    have rm (y:X) : y∈rem ↔ y∈xs ∧ y∉whole := by simp [rem]
    have xw:x∈whole:=(wm x).mpr ⟨0,g0 x⟩
    have rclose (y:X) (yr:y∈rem) (i:Fin p) : g i y∈rem := by
      obtain ⟨yx,no⟩:=(rm _).mp yr
      refine (rm _).mpr ⟨closed _ yx i,?_⟩
      intro bad;obtain ⟨j,hit⟩:=(wm _).mp bad
      apply no;(apply (wm _).mpr);refine ⟨-i+j,?_⟩
      rw [ga,hit,←ga,show -i+i=0 by grind +ring,g0]
    have rlen : rem.length<xs.length := by
      have distinct: (x::rem).Nodup := List.nodup_cons.mpr
        ⟨fun inr=>((rm _).mp inr).2 xw,nd.filter _⟩
      have bound:=distinct.length_le_of_subset (l₂:=xs) (by
        intro a mem;rcases List.mem_cons.mp mem with eq|mem
        · simpa [eq] using inx
        · exact ((rm _).mp mem).1)
      simp at bound;omega
    have rzero:=peel rem (nd.filter _) rclose
    let selected:=xs.filter (fun y=>decide (y∈whole))
    have sm (y:X) : y∈selected ↔ y∈whole := by
      have feed (occupies:y∈whole) : y∈xs := by obtain ⟨i,rfl⟩:=(wm y).mp occupies;exact closed x inx i
      simp [selected];exact feed
    have perm:xs.Perm (selected++rem) := by
      apply (List.perm_ext_iff_of_nodup nd ?_).mpr
      · intro y;simp only [List.mem_append,sm,rm];by_cases inw:y∈whole
        · obtain ⟨i,rfl⟩:=(wm _).mp inw;exact ⟨fun _=>Or.inl inw,fun _=>closed x inx i⟩
        · simp [inw]
      · apply List.pairwise_append.mpr
        exact ⟨nd.filter _,nd.filter _,fun a aa b bb eq=>((rm b).mp bb).2 (eq ▸ (sm a).mp aa)⟩
    rw [sum_perm perm,sum_append,rzero]
    rcases fixed_or_injective big prime g g0 ga x with stable|inj
    · have singleton:selected.Perm [x] := by
        apply (List.perm_ext_iff_of_nodup (nd.filter _) (by simp)).mpr
        intro y;rw [sm,wm];simp only [List.mem_singleton]
        exact ⟨fun ⟨i,hi⟩=>hi.symm.trans (stable i),fun eq=>⟨0,(g0 _).trans eq.symm⟩⟩
      rw [sum_perm singleton,total,total,fixed x stable];grind +ring
    · have wdn:whole.Nodup:=List.pairwise_map.mpr ((List.nodup_finRange p).imp (fun ne eq=>ne (inj _ _ eq)))
      have per:= (List.perm_ext_iff_of_nodup (nd.filter _) wdn).mpr sm
      rw [sum_perm per,sum_map,congr (List.finRange p) (fun i=>invariant i x),sum_constant]
      have mod0 : (OfNat.ofNat (List.finRange p).length:Fin p)=0 := by apply Fin.ext;change (List.finRange p).length%p=0%p;simp
      rw [mod0];grind +ring
    termination_by xs.length
    decreasing_by exact rlen
  exact peel domain nd closed

#print axioms fixed_or_injective
#print axioms vanishes
end Ramsey552.PrimeOrbit
