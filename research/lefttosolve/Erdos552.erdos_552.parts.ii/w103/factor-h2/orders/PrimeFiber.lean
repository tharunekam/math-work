import PrimeRuler
import RegularOrders

/-! Lift a graph on at most p classes to a graph with p vertices in every class.
An edge above the class pair i,j joins the fiber labels x,y with x+y = i*j modulo p. -/
namespace Ramsey552.PrimeFiber
open Ramsey552.EdgePentagons Ramsey552.RegularOrders
abbrev Vertex (t p : Nat) := Fin t × Fin p

def Block {t p : Nat} (u a : Vertex t p) : Prop :=
  (p : Int) ∣ (u.2.val : Int) + a.2.val - (u.1.val : Int)*a.1.val

private theorem symmetric {t p : Nat} {u a : Vertex t p} (h : Block u a) : Block a u := by
  change (p : Int) ∣ _ at h ⊢
  rw [Int.add_comm (a.2.val : Int),Int.mul_comm (a.1.val : Int)]
  exact h

private theorem same_label {p x y : Nat} (hx : x<p) (hy : y<p)
    (d : (p : Int) ∣ (x : Int)-y) : x=y := by
  have same := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd d)
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at same
  omega

private theorem one_in_class {t p : Nat} {u v a : Vertex t p} (same : u.1=v.1)
    (ua : Block u a) (va : Block v a) : u=v := by
  obtain ⟨m,hm⟩ := ua
  obtain ⟨n,hn⟩ := va
  rw [same] at hm
  have divides : (p : Int) ∣ (u.2.val : Int) - v.2.val := by
    refine ⟨m-n,?_⟩
    rw [Int.mul_sub]
    omega
  exact Prod.ext same (Fin.ext (same_label u.2.isLt v.2.isLt divides))

private theorem rectangle {p i j a b x y z w : Int}
    (ua : p ∣ x+z-i*a) (va : p ∣ y+z-j*a)
    (ub : p ∣ x+w-i*b) (vb : p ∣ y+w-j*b) : p ∣ (i-j)*(a-b) := by
  obtain ⟨m,hm⟩ := ua
  obtain ⟨n,hn⟩ := va
  obtain ⟨q,hq⟩ := ub
  obtain ⟨s,hs⟩ := vb
  refine ⟨-m+n+q-s,?_⟩
  calc
    (i-j)*(a-b) = -(x+z-i*a)+(y+z-j*a)+(x+w-i*b)-(y+w-j*b) := by grind
    _ = _ := by rw [hm,hn,hq,hs];grind

def graph {t p : Nat} (E : Fin t → Fin t → Prop)
    (sym : ∀ {i j}, E i j → E j i) (irr : ∀ i, ¬ E i i) (region : t≤p)
    (prime : PrimeRuler.PrimeDivisor p) : Graph (Vertex t p) where
  adj u a := E u.1 a.1 ∧ Block u a
  symm h := ⟨sym h.1,symmetric h.2⟩
  loopless u h := irr u.1 h.1
  unique := by
    intro u v a b distinct ua va ub vb
    have rect := rectangle ua.2 va.2 ub.2 vb.2
    rcases prime _ _ rect with left|right
    · have eq := same_label (Nat.lt_of_lt_of_le u.1.isLt region)
          (Nat.lt_of_lt_of_le v.1.isLt region) left
      exact (distinct (one_in_class (Fin.ext eq) ua.2 va.2)).elim
    · have eq := same_label (Nat.lt_of_lt_of_le a.1.isLt region)
          (Nat.lt_of_lt_of_le b.1.isLt region) right
      exact one_in_class (Fin.ext eq) (symmetric ua.2) (symmetric ub.2)

def residue {p : Nat} (pos : 0<p) (z : Int) : Fin p :=
  ⟨(z%p).toNat,(Int.toNat_lt (Int.emod_nonneg _ (by omega))).2 (Int.emod_lt_of_pos _ (by omega))⟩

private theorem residue_val {p : Nat} (pos : 0<p) (z : Int) :
    ((residue pos z).val : Int) = z%p := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

def neighbor {t p : Nat} (pos : 0<p) (u : Vertex t p) (j : Fin t) : Vertex t p :=
  (j,residue pos ((u.1.val : Int)*j.val-u.2.val))

private theorem neighbor_block {t p : Nat} (pos : 0<p) (u : Vertex t p) (j : Fin t) :
    Block u (neighbor pos u j) := by
  unfold Block neighbor
  dsimp only
  rw [residue_val]
  have h := Int.dvd_emod_sub_self (x:=(u.1.val : Int)*j.val-u.2.val) (m:=(p : Int))
  obtain ⟨m,hm⟩ := h
  exact ⟨m,by omega⟩

/-- A neighbor in a base class lifts uniquely from each vertex. -/
theorem degree {t p k : Nat} {E : Fin t → Fin t → Prop}
    (sym : ∀ {i j}, E i j → E j i) (irr : ∀ i, ¬ E i i) (region : t≤p)
    (pos : 0<p) (prime : PrimeRuler.PrimeDivisor p)
    (base : ∀ x, ∃ f : Fin k → Fin t, (∀ i j, f i=f j → i=j) ∧ ∀ y, E x y ↔ ∃ i, f i=y) :
    Degree (graph E sym irr region prime) k := by
  intro u
  obtain ⟨f,inj,onto⟩ := base u.1
  refine ⟨fun i => neighbor pos u (f i),fun i j e => inj i j (congrArg Prod.fst e),?_⟩
  intro y
  change E u.1 y.1 ∧ Block u y ↔ _
  constructor
  · rintro ⟨edge,block⟩
    obtain ⟨i,hi⟩ := (onto y.1).mp edge
    exact ⟨i,one_in_class hi (symmetric (neighbor_block pos u (f i))) (symmetric block)⟩
  · rintro ⟨i,rfl⟩
    exact ⟨(onto (f i)).mpr ⟨i,rfl⟩, neighbor_block pos u (f i)⟩

def encode {t p : Nat} (u : Vertex t p) : Fin (t*p) :=
  ⟨u.2.val+u.1.val*p,by
    have bound := Nat.mul_le_mul_right p (show u.1.val+1≤t from u.1.isLt)
    rw [Nat.add_mul,Nat.one_mul] at bound
    have := u.2.isLt
    omega⟩

def decode {t p : Nat} (pos : 0<p) (z : Fin (t*p)) : Vertex t p :=
  (⟨z.val/p,(Nat.div_lt_iff_lt_mul pos).2 z.isLt⟩,⟨z.val%p,Nat.mod_lt _ pos⟩)

theorem decode_encode {t p : Nat} (pos : 0<p) (u : Vertex t p) : decode pos (encode u)=u := by
  apply Prod.ext <;> apply Fin.ext
  · dsimp only [decode,encode]
    rw [Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt u.2.isLt,Nat.zero_add]
  · dsimp only [decode,encode]
    rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt u.2.isLt]

theorem encode_decode {t p : Nat} (pos : 0<p) (z : Fin (t*p)) : encode (decode pos z)=z := by
  apply Fin.ext
  dsimp only [decode,encode]
  rw [Nat.mul_comm (z.val/p)]
  exact Nat.mod_add_div _ _

theorem class_order {t p k : Nat} {E : Fin t → Fin t → Prop}
    (sym : ∀ {i j}, E i j → E j i) (irr : ∀ i, ¬ E i i) (region : t≤p)
    (pos : 0<p) (prime : PrimeRuler.PrimeDivisor p)
    (base : ∀ x, ∃ f : Fin k → Fin t, (∀ i j, f i=f j → i=j) ∧ ∀ y, E x y ↔ ∃ i, f i=y) :
    ExistsAt k (t*p) :=
  ⟨_,transport_degree (degree (E:=E) sym irr region pos prime base) encode (decode pos)
    (decode_encode pos) (encode_decode pos)⟩

def skipClass {k : Nat} (x : Fin (k+1)) (i : Fin k) : Fin (k+1) :=
  ⟨if i.val<x.val then i.val else i.val+1,by split <;> have := i.isLt <;> omega⟩

private theorem complete_degree {k : Nat} (x : Fin (k+1)) :
    ∃ f : Fin k → Fin (k+1), (∀ i j, f i=f j → i=j) ∧ ∀ y, x≠y ↔ ∃ i, f i=y := by
  refine ⟨skipClass x,?_,?_⟩
  · intro i j e
    have vals := congrArg Fin.val e
    apply Fin.ext
    dsimp only [skipClass] at vals
    split at vals <;> split at vals <;> omega
  · intro y
    constructor
    · intro ne
      have diff : x.val≠y.val := fun eq => ne (Fin.ext eq)
      have xl := x.isLt
      have yl := y.isLt
      by_cases less : y.val<x.val
      · let i : Fin k := ⟨y.val,by omega⟩
        exact ⟨i,Fin.ext (if_pos less)⟩
      · let i : Fin k := ⟨y.val-1,by omega⟩
        refine ⟨i,Fin.ext ?_⟩
        dsimp only [skipClass,i]
        rw [if_neg (by omega)]
        omega
    · rintro ⟨i,rfl⟩ eq
      have vals := congrArg Fin.val eq
      dsimp only [skipClass] at vals
      split at vals <;> omega

/-- The complete base graph on k+1 classes gives the exact order (k+1)p. -/
theorem possible {k p : Nat} (prime : PrimeRuler.PrimeDivisor p) (bound : k<p) :
    ExistsAt k ((k+1)*p) :=
  class_order (E:=fun i j => i≠j) (fun h => Ne.symm h) (fun _ => fun h => h rfl)
    bound (by omega) prime complete_degree

#print axioms degree
#print axioms class_order
#print axioms possible
end Ramsey552.PrimeFiber
