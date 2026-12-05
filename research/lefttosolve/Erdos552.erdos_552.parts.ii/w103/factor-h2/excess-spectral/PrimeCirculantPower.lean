import PrimeWalkTrace

/-! A pth power of a circulant over residues modulo p has no off-diagonal entries. -/
namespace Ramsey552.PrimeCirculantPower
open Lean.Grind PivotTrace PrimeOrbit PrimeWords PrimeInvolution PrimeWalkTrace
variable {p:Nat} [NeZero p]

def Circulant (B:Matrix (Fin p) (Fin p)) : Prop :=
  ∀i j v,B (i+v) (j+v)=B i j

theorem shift_total (a:Fin p) (f:Fin p→Fin p) :
    total (List.finRange p) (fun i=>f (i+a))=total (List.finRange p) f := by
  let t:=List.finRange p
  have inj:∀i j:Fin p,i+a=j+a→i=j:=by intro i j e;grind +ring
  have unique:(t.map (fun i=>i+a)).Nodup := List.pairwise_map.mpr
    ((List.nodup_finRange p).imp (fun ne eq=>ne (inj _ _ eq)))
  have per:(t.map (fun i=>i+a)).Perm t := by
    apply (List.perm_ext_iff_of_nodup unique (List.nodup_finRange p)).mpr
    intro i
    exact ⟨fun _=>List.mem_finRange i,fun _=>List.mem_map.mpr ⟨i-a,List.mem_finRange _,by grind +ring⟩⟩
  exact (sum_map t _ f).symm.trans (sum_perm per f)

theorem power_circulant (B:Matrix (Fin p) (Fin p)) (circ:Circulant B) (n:Nat) :
    Circulant (power (List.finRange p) B n) := by
  induction n with
  | zero =>
    intro i j s
    change delta (F:=Fin p) (i+s) (j+s)=delta i j
    have eq : i+s=j+s ↔ i=j := by constructor <;> intro e <;> grind +ring
    simp [delta,eq]
  | succ n ih =>
    intro i j s
    let Q:=power (List.finRange p) B n
    change total _ (fun u=>B (i+s) u*Q u (j+s))=total _ (fun u=>B i u*Q u j)
    rw [←shift_total s (fun u=>B (i+s) u*Q u (j+s))]
    apply PivotTrace.congr;intro u;rw [circ,show Q (u+s) (j+s)=Q u j from ih u j s]

def stepSum : List (Fin p)→Fin p
  | []=>0
  | u::us=>u+stepSum us

def stepProduct (b:Fin p→Fin p) : List (Fin p)→Fin p
  | []=>1
  | u::us=>b u*stepProduct b us

def stepWeight (b:Fin p→Fin p) (i j:Fin p) (xs:List (Fin p)) : Fin p :=
  stepProduct b xs*delta (i+stepSum xs) j

private theorem perm_weight (b:Fin p→Fin p) (i j:Fin p) {xs ys:List (Fin p)} (per:xs.Perm ys) :
    stepWeight b i j xs=stepWeight b i j ys := by
  have e : stepSum xs=stepSum ys ∧ stepProduct b xs=stepProduct b ys := by
    induction per with
    | nil => exact ⟨rfl,rfl⟩
    | cons k _ ih => simp [stepSum,stepProduct,ih]
    | swap u v l => simp only [stepSum,stepProduct];constructor <;> grind +ring
    | trans _ _ h s => exact ⟨h.1.trans s.1,h.2.trans s.2⟩
  simp only [stepWeight,e]

private theorem sum_rep (x:Fin p) (n:Nat) : stepSum (List.replicate n x)=(OfNat.ofNat n:Fin p)*x := by
  induction n with
  | zero => change 0=0*x;grind +ring
  | succ n ih => rw [List.replicate_succ,stepSum,ih,Lean.Grind.Fin.ofNat_succ];grind +ring

theorem representation (B:Matrix (Fin p) (Fin p)) (circ:Circulant B) (n:Nat) (i j:Fin p) :
    total (words (List.finRange p) n) (fun f=>stepWeight (B 0) i j (List.ofFn f))=
      power (List.finRange p) B n i j := by
  induction n generalizing i j with
  | zero =>
    simp only [words,List.ofFn_zero,total,power,stepWeight,stepProduct,stepSum]
    rw [Lean.Grind.Fin.add_zero];grind +ring
  | succ n ih =>
    rw [successor]
    let Q:=power (List.finRange p) B n
    change total _ _=total _ (fun u=>B i u*Q u j)
    rw [←shift_total i (fun u=>B i u*Q u j)]
    apply PivotTrace.congr;intro v
    have init : B i (v+i)=B 0 v := by simpa only [Fin.zero_add] using circ 0 v i
    have split (f:Fin n→Fin p) :
        stepWeight (B 0) i j (List.ofFn (cons v f))=B 0 v*stepWeight (B 0) (v+i) j (List.ofFn f) := by
      rw [List.ofFn_succ]
      change (B 0 v*stepProduct (B 0) (List.ofFn f))*delta (i+(v+stepSum (List.ofFn f))) j=
        B 0 v*(stepProduct (B 0) (List.ofFn f)*delta (v+i+stepSum (List.ofFn f)) j)
      rw [show i+(v+stepSum (List.ofFn f))=v+i+stepSum (List.ofFn f) by grind +ring]
      grind +ring
    rw [congr (words _ n) split,scale,ih,init]

theorem diagonal (big:1<p) (prime:PrimeRuler.PrimeDivisor p) (B:Matrix (Fin p) (Fin p))
    (circ:Circulant B) (i j:Fin p) (diff:i≠j) : power (List.finRange p) B p i j=0 := by
  rw [←representation B circ]
  apply rotations big prime _ (List.nodup_finRange _) (fun v=>List.mem_finRange v)
  · intro f
    rw [rotate_list]
    have head:List.ofFn f=f 0::(List.ofFn f).tail := by
      have cons {n:Nat} (g:Fin (n+1)→Fin p):List.ofFn g=g 0::(List.ofFn g).tail:=by rw [List.ofFn_succ];rfl
      cases p with
      | zero => omega
      | succ n => exact cons _
    apply perm_weight
    rw [head] at ⊢
    simp only [List.tail_cons]
    exact List.perm_append_singleton _ _
  · intro x
    have rep (n:Nat):List.ofFn (fun _:Fin n=>x)=List.replicate n x := by
      induction n with
      | zero => rfl
      | succ n ih => rw [List.ofFn_succ,ih,List.replicate_succ]
    have p0:(OfNat.ofNat p:Fin p)=0:=Fin.ext (by change p%p=0%p;simp)
    simp [stepWeight,rep,sum_rep,p0,delta,diff,Lean.Grind.Fin.zero_mul];grind +ring

#print axioms power_circulant
#print axioms diagonal
end Ramsey552.PrimeCirculantPower
