module
prelude
public import ListTripleBridge
public import Init.Data.List.Pairwise
public import Init.Omega
public import Init.RCases

@[expose] public section
namespace Erdos41.UncoloredShift

structure Pair where
  lo : Nat
  hi : Nat
deriving DecidableEq
structure Row where
  pos : Pair
  neg : Pair
deriving DecidableEq

def Pair.slots (p : Pair) : List Nat := if p.lo=p.hi then [p.lo] else [p.lo,p.hi]
def Pair.other (p : Pair) (z : Nat) : Nat := if z=p.lo then p.hi else p.lo
def Pair.valid (p : Pair) (P : Nat → Prop) : Prop := P p.lo ∧ P p.hi ∧ p.lo≤p.hi
def Row.valid (r : Row) (P : Nat → Prop) (h : Nat) : Prop :=
  r.pos.valid P ∧ r.neg.valid P ∧ r.pos.lo+r.pos.hi=r.neg.lo+r.neg.hi+h
def Row.both (r : Row) : Bool := r.pos.lo==r.pos.hi && r.neg.lo==r.neg.hi

private theorem slot_iff {p : Pair} {z : Nat} : z∈p.slots ↔ z=p.lo ∨ z=p.hi := by
  unfold Pair.slots
  split <;> rename_i e <;> simp [e]
private theorem slot_distinct (p : Pair) : p.slots.Nodup := by
  unfold Pair.slots
  split <;> rename_i e <;> simp [e]
private theorem remainder {P : Nat → Prop} {p : Pair} (v : p.valid P) {z : Nat}
    (hz : z∈p.slots) : P (p.other z) ∧ z+p.other z=p.lo+p.hi ∧ p.other z∈p.slots := by
  rcases slot_iff.mp hz with a|a
  · subst z
    simp [Pair.other,v.2.1,slot_iff]
  · subst z
    unfold Pair.other
    split <;> rename_i eq <;> simp [slot_iff,eq,Nat.add_comm,v.1]

private theorem support {P : Nat → Prop} {a b c : Nat} (ha : P a) (hb : P b) (hc : P c) :
    ∀ z∈[a,b,c], P z := by
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl <;> assumption

private theorem recover {P : Nat → Prop} (uniq : ListTripleBridge.Unique P)
    {x y : Nat} {n m : Pair} (hx : P x) (hy : P y) (vn : n.valid P) (vm : m.valid P)
    (off : x∉n.slots) (eq : x+m.lo+m.hi=y+n.lo+n.hi) : x=y ∧ n=m := by
  have perm := uniq [x,m.lo,m.hi] [y,n.lo,n.hi] (support hx vm.1 vm.2.1)
    (support hy vn.1 vn.2.1) rfl rfl
    (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have hit := perm.mem_iff.mp (show x∈[x,m.lo,m.hi] from .head _)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  have same : x=y := hit.elim id (fun e => False.elim (off (slot_iff.mpr e)))
  subst y
  have rest := perm.cons_inv
  have e := rest.mem_iff.mp (show m.lo∈[m.lo,m.hi] from .head _)
  have f := rest.mem_iff.mpr (show n.lo∈[n.lo,n.hi] from .head _)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e f
  have en := vn.2.2
  have em := vm.2.2
  have leq : n.lo=m.lo := by omega
  have heq : n.hi=m.hi := by omega
  exact ⟨rfl,by cases n; cases m; simp_all⟩

private theorem no_cross {P : Nat → Prop} {h : Nat}
    (noGap : ∀ a b, P a → P b → a≠b+h) {r : Row} (v : r.valid P h)
    {z : Nat} (p : z∈r.pos.slots) (n : z∈r.neg.slots) : False := by
  have ⟨hp,ep,_⟩ := remainder v.1 p
  have ⟨hn,en,_⟩ := remainder v.2.1 n
  have lag := v.2.2
  exact noGap _ _ hp hn (by omega)

private theorem side_unique {P : Nat → Prop} (uniq : ListTripleBridge.Unique P)
    {a b c d : Pair} (va : a.valid P) (vb : b.valid P) (vc : c.valid P) (vd : d.valid P)
    (sep : ∀ z∈a.slots, z∉b.slots)
    (eq : a.lo+a.hi+d.lo+d.hi=c.lo+c.hi+b.lo+b.hi) {z : Nat}
    (za : z∈a.slots) (zc : z∈c.slots) : a=c ∧ b=d := by
  have ⟨ha,ea,sa⟩ := remainder va za
  have ⟨hc,ec,_⟩ := remainder vc zc
  have ⟨same,bd⟩ := recover uniq ha hc vb vd (sep _ sa) (by omega)
  rcases slot_iff.mp za with za|za <;> rcases slot_iff.mp zc with zc|zc <;>
    have al := va.2.2 <;> have cl := vc.2.2 <;>
    have alo : a.lo=c.lo := by omega
  all_goals
    have ahi : a.hi=c.hi := by omega
    exact ⟨by cases a; cases c; simp_all,bd⟩

/-- For a shift outside the single differences, each endpoint in either orientation identifies its entire residual pair record. -/
theorem shared_slot_recovers {P : Nat → Prop} (uniq : ListTripleBridge.Unique P)
    {h : Nat} (noGap : ∀ a b, P a → P b → a≠b+h) {r s : Row}
    (vr : r.valid P h) (vs : s.valid P h) {z : Nat}
    (shared : (z∈r.pos.slots ∧ z∈s.pos.slots) ∨ (z∈r.neg.slots ∧ z∈s.neg.slots)) : r=s := by
  have er := vr.2.2
  have es := vs.2.2
  rcases shared with ⟨a,b⟩|⟨a,b⟩
  · have ⟨p,n⟩ := side_unique uniq vr.1 vr.2.1 vs.1 vs.2.1
      (fun _ x y => no_cross noGap vr x y) (by omega) a b
    cases r; cases s; simp_all
  · have ⟨n,p⟩ := side_unique uniq vr.2.1 vr.1 vs.2.1 vs.1
      (fun _ x y => no_cross noGap vr y x) (by omega) a b
    cases r; cases s; simp_all


private theorem pair_eq {a b : Pair} (e : a.lo=b.lo) (f : a.hi=b.hi) : a=b := by
  cases a; cases b; simp_all

private theorem double_unique {P : Nat → Prop} (uniq : ListTripleBridge.Unique P)
    {h : Nat} (positive : 0<h) {r s : Row} (vr : r.valid P h) (vs : s.valid P h)
    (dr : r.both=true) (ds : s.both=true) : r=s := by
  simp only [Row.both,Bool.and_eq_true,beq_iff_eq] at dr ds
  have er := vr.2.2
  have es := vs.2.2
  have perm := uniq [r.pos.lo,r.pos.lo,s.neg.lo] [r.pos.lo,s.pos.lo,r.neg.lo]
    (support vr.1.1 vr.1.1 vs.2.1.1) (support vr.1.1 vs.1.1 vr.2.1.1)
    rfl rfl (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have e := perm.cons_inv.mem_iff.mp (show r.pos.lo∈[r.pos.lo,s.neg.lo] from .head _)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  have p : r.pos.lo=s.pos.lo := by omega
  have n : r.neg.lo=s.neg.lo := by omega
  have ep : r.pos=s.pos := pair_eq p (by omega)
  have en : r.neg=s.neg := pair_eq n (by omega)
  cases r; cases s; simp_all

private theorem slots_length (xs : List Row) :
    3*xs.length ≤ (xs.flatMap (fun r => r.pos.slots)).length+
      (xs.flatMap (fun r => r.neg.slots)).length+(xs.filter Row.both).length := by
  induction xs with
  | nil => simp
  | cons r xs ih =>
    rcases Classical.em (r.pos.lo=r.pos.hi) with p|p <;>
      rcases Classical.em (r.neg.lo=r.neg.hi) with n|n <;>
      simp [List.flatMap_cons,Pair.slots,Row.both,p,n] at * <;> omega

private theorem few {α : Type} (xs : List α) (nd : xs.Nodup)
    (unique : ∀ a∈xs, ∀ b∈xs, a=b) : xs.length≤1 := by
  cases xs with
  | nil => simp
  | cons a xs =>
    cases xs with
    | nil => simp
    | cons b xs =>
      have eq := unique a (by simp) b (by simp)
      exact False.elim ((List.nodup_cons.mp nd).1 (by simp [eq]))

private theorem slot_budget (vertices : List Nat) (xs : List Row) (f : Row → Pair)
    (nd : xs.Nodup) (covered : ∀r∈xs, (f r).valid (fun x => x∈vertices))
    (ident : ∀r∈xs,∀s∈xs,∀z∈(f r).slots,z∈(f s).slots → r=s) :
    (xs.flatMap (fun r => (f r).slots)).length ≤ vertices.length := by
  have distinct : (xs.flatMap (fun r => (f r).slots)).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · exact fun r _ => slot_distinct (f r)
    · apply List.Pairwise.imp_of_mem _ nd
      intro r s hr hs ne i hi j hj eq
      subst j
      exact ne (ident r hr s hs i hi hj)
  apply distinct.length_le_of_subset
  intro z hz
  obtain ⟨r,hr,hit⟩ := List.mem_flatMap.mp hz
  rcases slot_iff.mp hit with e|e
  · exact e ▸ (covered r hr).1
  · exact e ▸ (covered r hr).2.1

/-- The residual pair records at a fixed positive shift which is not an old
gap satisfy the sharp leading two-thirds bound, allowing loops in either pair. -/
theorem sharp_pair_budget (vertices : List Nat)
    (uniq : ListTripleBridge.Unique (fun x => x∈vertices)) {h : Nat}
    (positive : 0<h) (noGap : ∀a b, a∈vertices → b∈vertices → a≠b+h)
    (xs : List Row) (nd : xs.Nodup)
    (valid : ∀r∈xs, r.valid (fun x => x∈vertices) h) :
    3*xs.length≤2*vertices.length+1 := by
  have p := slot_budget vertices xs Row.pos nd (fun r hr => (valid r hr).1)
    (fun r hr s hs _ a b => shared_slot_recovers uniq noGap (valid r hr) (valid s hs) (.inl ⟨a,b⟩))
  have n := slot_budget vertices xs Row.neg nd (fun r hr => (valid r hr).2.1)
    (fun r hr s hs _ a b => shared_slot_recovers uniq noGap (valid r hr) (valid s hs) (.inr ⟨a,b⟩))
  have z := few (xs.filter Row.both) (nd.filter _) (by
    intro r hr s hs
    have ⟨a,b⟩ := List.mem_filter.mp hr
    have ⟨c,d⟩ := List.mem_filter.mp hs
    exact double_unique uniq positive (valid r a) (valid s c) b d)
  have budget := slots_length xs
  omega

end Erdos41.UncoloredShift
#print axioms Erdos41.UncoloredShift.shared_slot_recovers
#print axioms Erdos41.UncoloredShift.sharp_pair_budget
