import CompactSpokeProgression

namespace Erdos132.SpokeHoleCover
open Erdos132.IntegerPolynomialTape Erdos132.CompactSpokeChart
open scoped Classical

def target : Claim→Option ℕ
  | .fourth _ t=>some t
  | _=>none

/-- All arithmetic in this proposition is an ordinary stock-proved boolean.
Different cells of a single polygon can use different prime characters. -/
def cell (m : ℕ) (modulus : Row) (j k : ℕ) (site : Option ℕ) : Prop :=
  ∃c : Claim,target c=site ∧ ∃p u : ℕ,p.Prime ∧ IsPrimitiveRoot (u:ZMod p) m ∧
    checkedClaim m p u modulus (m/2) j k c=true

def cover (m : ℕ) (modulus : Row) (limit : ℕ) (shapes : List (List ℕ)) (j k : ℕ) : Prop :=
  cell m modulus j k none ∨ ∃S : List ℕ,S.Nodup ∧
    (limit<S.length ∨ S∈shapes) ∧ ∀t∈S,t<m ∧ cell m modulus j k (some t)

private theorem singleton_effect {m : ℕ} (modulus : Row) (z w p : ℂ) (i d j k : ℕ)
    (use : ∀(q u : ℕ) [Fact q.Prime],IsPrimitiveRoot (u:ZMod q) m→∀c : Claim,
      checkedClaim m q u modulus (m/2) j k c=true→consequence m z w p i d c)
    (v : Option ℕ) (cert : cell m modulus j k v) :
    match v with
    | none=>False
    | some t=>¬IsOld m z w p ((i+d*t)%m) := by
  obtain ⟨c,site,q,u,prime,root,test⟩:=cert
  letI : Fact q.Prime:=⟨prime⟩
  have result:=use q u root c test
  subst v
  cases c <;> exact result

/-- An affine primitive step preserves every distinct residue represented by
a site exponent, including after a nonzero rotation of the polygon. -/
theorem affine_injective {m : ℕ} (hm : 0<m) {z : ℂ} (root : IsPrimitiveRoot z m)
    (i d : ℕ) (coprime : Nat.Coprime d m) {a b : ℕ} (ha : a<m) (hb : b<m)
    (eq : (i+d*a)%m=(i+d*b)%m) : a=b := by
  have nz : z≠0:=(root.isUnit hm.ne').ne_zero
  have e:=congrArg (fun j:ℕ=>z^j) eq
  have unfolded : z^i*(z^d)^a=z^i*(z^d)^b := by
    simpa only [ObserverPaletteReindex.mod_pow root.pow_eq_one,pow_add,pow_mul] using e
  exact (root.pow_of_coprime d coprime).pow_inj ha hb (mul_left_cancel₀ (pow_ne_zero i nz) unfolded)

/-- Every genuine cross-labelled site with two adjacent old anchors must satisfy
one of the small supports of the audited row. All fourth sites in that support
belong to the actual marked set. Supports larger than it are impossible by
injectivity of the primitive step. -/
theorem force_shape {m : ℕ} (hm : 3≤m) {z w p : ℂ} (root : IsPrimitiveRoot z m)
    (wu : ‖w‖=1) (away : w^(2*m)≠1) (nc : p≠0) (oc : ‖p‖≠1)
    (modulus : Row) (vanish : ∀g:ℂ,IsPrimitiveRoot g m→val g modulus=0)
    (limit : ℕ) (shapes : List (List ℕ))
    (all : ∀j<m+m/2,∀k<m+m/2,cover m modulus limit shapes j k)
    (H : Finset ℕ) (budget : H.card≤limit)
    (marked : ∀t<m,¬IsOld m z w p t→t∈H)
    (i b d : ℕ) (cp : Nat.Coprime d m) (cross : dist p (z^i)=dist 1 (w*z^b))
    (one : (i+d)%m∉H) (two : (i+d*2)%m∉H) :
    ∃S∈shapes,∀t∈S,(i+d*t)%m∈H := by
  classical
  have pos : 0<m:=by omega
  have yes (t : ℕ) (miss : t%m∉H) : IsOld m z w p (t%m) := by
    by_contra no
    exact miss (marked _ (Nat.mod_lt _ pos) no)
  obtain ⟨j,jb,k,kb,use⟩:=progression hm root wu away nc oc modulus vanish i b d cp cross
    (yes _ one) (yes _ two)
  rcases all j jb k kb with immediate|⟨S,noDup,size,rows⟩
  · exact (singleton_effect modulus z w p i d j k use none immediate).elim
  · have forced (t : ℕ) (mem : t∈S) : (i+d*t)%m∈H :=
      marked _ (Nat.mod_lt _ pos) (singleton_effect modulus z w p i d j k use (some t) (rows t mem).2)
    rcases size with large|small
    · have lower : S.toFinset.card≤H.card:=Finset.card_le_card_of_injOn
        (fun t=>(i+d*t)%m) (fun t ht=>forced t (List.mem_toFinset.mp ht))
        (fun a ha b hb eq=>affine_injective pos root i d cp
          (rows a (List.mem_toFinset.mp ha)).1 (rows b (List.mem_toFinset.mp hb)).1 eq)
      have c : S.toFinset.card=S.length:=List.toFinset_card_of_nodup noDup
      omega
    · exact ⟨S,small,forced⟩

end Erdos132.SpokeHoleCover
#print axioms Erdos132.SpokeHoleCover.affine_injective
#print axioms Erdos132.SpokeHoleCover.force_shape
