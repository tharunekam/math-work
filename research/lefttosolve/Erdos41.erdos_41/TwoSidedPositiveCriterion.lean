module
prelude
public import ListTripleBridge
public import Init.Data.List.Sort.Lemmas
public import Init.Data.List.Pairwise
public import Init.ByCases

@[expose] public section
namespace Erdos41.TwoSidedPositiveCriterion
open ListTripleBridge

/-- Positive high uniqueness in the row shifted by a suffix minimum. -/
def Forward (P : Nat → Prop) : Prop :=
  ∀ m x a b y c d t : Nat, P m → P x → P a → P b → P y → P c → P d →
    m≤a → m≤b → m≤c → m≤d → 0<t → m+x=a+b+t → m+y=c+d+t → x=y

/-- Positive high uniqueness in the row reflected about a prefix maximum. -/
def Backward (P : Nat → Prop) : Prop :=
  ∀ M x a b y c d t : Nat, P M → P x → P a → P b → P y → P c → P d →
    a≤M → b≤M → c≤M → d≤M → 0<t → a+b=M+x+t → c+d=M+y+t → x=y

private theorem supported {P : Nat → Prop} {a b c : Nat} (ha : P a) (hb : P b) (hc : P c) :
    ∀z,z∈[a,b,c] → P z := by
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl <;> assumption

theorem tests_of_unique {P : Nat → Prop} (B : Unique P) : Forward P ∧ Backward P := by
  constructor <;> intro m x a b y c d t hm hx ha hb hy hc hd h1 h2 h3 h4 pt ex ey
  all_goals
    have perm := B [x,c,d] [y,a,b] (supported hx hc hd) (supported hy ha hb)
      rfl rfl (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
    have mem := perm.mem_iff.mp (show x∈[x,c,d] from .head _)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    omega

private theorem equal_highs {P : Nat → Prop} (forw : Forward P)
    {x u y v : Nat} (hx : P x) (hu : P u) (hy : P y) (hv : P v)
    (pos : u<x) (eq : x+v=y+u) : x=y := by
  rcases Nat.le_total u v with le|le
  · exact forw u x u u y v u (x-u) hu hx hu hu hy hv hu
      (Nat.le_refl _) (Nat.le_refl _) le (Nat.le_refl _) (by omega) (by omega) (by omega)
  · exact forw v x u v y v v (x-u) hv hx hu hv hy hv hv
      le (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (by omega) (by omega) (by omega)

theorem pairs {P : Nat → Prop} (forw : Forward P) {a b c d : Nat}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d) (eq : a+b=c+d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  rcases Nat.lt_trichotomy a c with lt|same|gt
  · have high := equal_highs forw hb hd hc ha (by omega) (by omega)
    exact Or.inr ⟨by omega,high⟩
  · exact Or.inl ⟨same,by omega⟩
  · have high := equal_highs forw ha hc hd hb gt (by omega)
    exact Or.inr ⟨high,by omega⟩

theorem sorted {P : Nat → Prop} (forw : Forward P) (back : Backward P)
    {a b c d e f : Nat} (ha : P a) (hb : P b) (hc : P c)
    (hd : P d) (he : P e) (hf : P f)
    (ab : a≤b) (bc : b≤c) (de : d≤e) (ef : e≤f)
    (sum : a+b+c=d+e+f) : a=d ∧ b=e ∧ c=f := by
  let lo := min a d
  let hi := max c f
  have ml : P lo := by
    rcases Nat.le_total a d with h|h
    · simpa only [lo,Nat.min_eq_left h] using ha
    · simpa only [lo,Nat.min_eq_right h] using hd
  have mh : P hi := by
    rcases Nat.le_total c f with h|h
    · simpa only [hi,Nat.max_eq_right h] using hf
    · simpa only [hi,Nat.max_eq_left h] using hc
  have la : lo≤a := Nat.min_le_left _ _
  have ld : lo≤d := Nat.min_le_right _ _
  have ch : c≤hi := Nat.le_max_left _ _
  have fh : f≤hi := Nat.le_max_right _ _
  by_cases pos : a+b+c<lo+c+f
  · have hit := forw lo c d e f a b (lo+c+f-(a+b+c)) ml hc hd he hf ha hb
      ld (by omega) la (by omega) (by omega) (by omega) (by omega)
    have pair := pairs forw ha hb hd he (by omega)
    exact ⟨by omega,by omega,hit⟩
  by_cases neg : hi+a+d<a+b+c
  · have hit := back hi a e f d b c (a+b+c-(hi+a+d)) mh ha he hf hd hb hc
      (by omega) fh (by omega) ch (by omega) (by omega) (by omega)
    have pair := pairs forw hb hc he hf (by omega)
    exact ⟨hit,by omega,by omega⟩
  rcases Nat.le_total a d with ad|da
  · rcases Nat.le_total c f with cf|fc
    · simp only [lo,hi,Nat.min_eq_left ad,Nat.max_eq_right cf] at pos neg
      exact ⟨by omega,by omega,by omega⟩
    · simp only [lo,hi,Nat.min_eq_left ad,Nat.max_eq_left fc] at pos neg
      have pair := pairs forw ha hc hb hb (by omega)
      exact ⟨by omega,by omega,by omega⟩
  · rcases Nat.le_total c f with cf|fc
    · simp only [lo,hi,Nat.min_eq_right da,Nat.max_eq_right cf] at pos neg
      have pair := pairs forw hd hf he he (by omega)
      exact ⟨by omega,by omega,by omega⟩
    · simp only [lo,hi,Nat.min_eq_right da,Nat.max_eq_left fc] at pos neg
      exact ⟨by omega,by omega,by omega⟩

private theorem form (u : List Nat) (hl : u.length=3) : ∃a b c,u=[a,b,c] := by
  cases u with
  | nil => simp at hl
  | cons a l =>
    cases l with
    | nil => simp at hl
    | cons b l =>
      cases l with
      | nil => simp at hl
      | cons c l =>
        cases l with
        | nil => exact ⟨a,b,c,rfl⟩
        | cons d l => simp only [List.length_cons] at hl; omega

private theorem ordered (u : List Nat) (hl : u.length=3) :
    ∃a b c,a≤b ∧ b≤c ∧ [a,b,c].Perm u := by
  let cmp (a b : Nat) := decide (a≤b)
  have perm := List.mergeSort_perm u cmp
  obtain ⟨a,b,c,eq⟩ := form (u.mergeSort cmp) (perm.length_eq.trans hl)
  have sr : (u.mergeSort cmp).Pairwise (·≤·) := by
    have hh := List.pairwise_mergeSort (le := cmp)
      (fun a b c hab hbc => by simp [cmp] at * <;> omega)
      (fun a b => by simp [cmp] <;> omega) u
    simpa [cmp] using hh
  rw [eq] at sr perm
  have h := List.pairwise_cons.mp sr
  exact ⟨a,b,c,h.1 b (by simp),(List.pairwise_cons.mp h.2).1 c (by simp),perm⟩

theorem iff_unique (P : Nat → Prop) : Unique P ↔ Forward P ∧ Backward P := by
  constructor
  · exact tests_of_unique
  · rintro ⟨forw,back⟩ u v su sv lu lv total
    obtain ⟨a,b,c,ab,bc,pu⟩ := ordered u lu
    obtain ⟨d,e,f,de,ef,pv⟩ := ordered v lv
    have left (t : Nat) (ht : t∈[a,b,c]) : P t := su _ (pu.mem_iff.mp ht)
    have right (t : Nat) (ht : t∈[d,e,f]) : P t := sv _ (pv.mem_iff.mp ht)
    have sums := pu.sum_nat.trans (total.trans pv.sum_nat.symm)
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at sums
    obtain ⟨ad,be,cf⟩ := sorted forw back (left a (by simp)) (left b (by simp))
      (left c (by simp)) (right d (by simp)) (right e (by simp)) (right f (by simp))
      ab bc de ef (by omega)
    subst d
    subst e
    subst f
    exact pu.symm.trans pv

end Erdos41.TwoSidedPositiveCriterion
#print axioms Erdos41.TwoSidedPositiveCriterion.pairs
#print axioms Erdos41.TwoSidedPositiveCriterion.sorted
#print axioms Erdos41.TwoSidedPositiveCriterion.iff_unique
