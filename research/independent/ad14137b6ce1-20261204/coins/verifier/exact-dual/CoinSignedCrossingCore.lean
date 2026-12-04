import CoinSignedBalancedCore

namespace CoinSignedDual

inductive SDigit where
  | neg | zero | pos
  deriving DecidableEq

def digitVal : SDigit → ℤ
  | .neg => -1
  | .zero => 0
  | .pos => 1

def digitP : SDigit → ℤ
  | .pos => 1
  | _ => 0

def digitN : SDigit → ℤ
  | .neg => 1
  | _ => 0

def SDValue : List SDigit → ℤ
  | [] => 0
  | d::ds => digitVal d + 2*SDValue ds

def SDPos : List SDigit → ℤ
  | [] => 0
  | d::ds => digitP d + SDPos ds

def SDNeg : List SDigit → ℤ
  | [] => 0
  | d::ds => digitN d + SDNeg ds

def binaryValue : List Bool → ℤ
  | [] => 0
  | x::w => bitInt x + 2*binaryValue w

theorem signed_nonneg (D : List SDigit) : 0 ≤ SDPos D ∧ 0 ≤ SDNeg D ∧
    (SDPos D=0 → SDValue D ≤ 0) := by
  induction D with
  | nil => simp [SDPos,SDNeg,SDValue]
  | cons x xs ih =>
    cases x <;> simp only [SDPos,SDNeg,SDValue,digitP,digitN,digitVal] <;> omega

theorem decode_step (x c : Bool) (s : SDigit) (k : ℤ)
    (h : digitVal s+2*k=bitInt x+bitInt c) :
    ∃ e : Bool, bitInt e=k ∧ Step x c e ∧ posDigit x c e=digitP s ∧ negDigit x c e=digitN s := by
  cases x <;> cases c <;> cases s <;>
    simp [Bool.exists_bool,bitInt,digitVal,digitP,digitN,Step,posDigit,negDigit,digit] at * <;> omega

/-- Arbitrarily long finite signed binary expansions normalize to a carry path
of the word's width without increasing either number of signs. -/
theorem normalize_signed (w : List Bool) (c : Bool) (D : List SDigit)
    (h : SDValue D=binaryValue w+bitInt c) :
    ∃ z∈port w c, z.1 ≤ SDPos D ∧ z.2 ≤ SDNeg D := by
  induction w generalizing c D with
  | nil =>
    have hs:=signed_nonneg D
    cases c
    · exact ⟨(0,0),by simp [port,Price.costs],hs.1,hs.2.1⟩
    · refine ⟨(1,0),by simp [port,Price.costs],?_,hs.2.1⟩
      have hv : SDValue D=1 := by simpa [binaryValue,bitInt] using h
      dsimp; omega
  | cons x w ih =>
    let s:=D.headD .zero
    let ds:=D.tail
    have hv : SDValue D=digitVal s+2*SDValue ds := by cases D <;> rfl
    have hp : SDPos D=digitP s+SDPos ds := by cases D <;> rfl
    have hn : SDNeg D=digitN s+SDNeg ds := by cases D <;> rfl
    have he : digitVal s+2*(SDValue ds-binaryValue w)=bitInt x+bitInt c := by
      dsimp only [binaryValue] at h; omega
    obtain ⟨e,hek,step,hp',hn'⟩ := decode_step x c s _ he
    obtain ⟨z,hz,zp,zn⟩ := ih e ds (by omega)
    refine ⟨_,(port_cons x c w _).mpr ⟨e,step,z,hz,rfl⟩,?_,?_⟩ <;> dsimp <;> omega

def encodeDigit (x c e : Bool) : SDigit :=
  if digit x c e=1 then .pos else if digit x c e= -1 then .neg else .zero

theorem encode_step {x c e : Bool} (h : Step x c e) :
    digitVal (encodeDigit x c e)=digit x c e ∧ digitP (encodeDigit x c e)=posDigit x c e ∧
      digitN (encodeDigit x c e)=negDigit x c e := by
  cases x <;> cases c <;> cases e <;>
    norm_num [Step,bitInt,encodeDigit,digit,digitP,digitN,digitVal,posDigit,negDigit] at *

theorem expansion_of_mem {w : List Bool} {c : Bool} {z : Price.Cost} (hz : z∈port w c) :
    ∃ D : List SDigit, SDValue D=binaryValue w+bitInt c ∧ SDPos D=z.1 ∧ SDNeg D=z.2 := by
  induction w generalizing c z with
  | nil =>
    cases c <;> simp [port,Price.costs] at hz <;> subst z
    · exact ⟨[],rfl,rfl,rfl⟩
    · exact ⟨[.pos],rfl,rfl,rfl⟩
  | cons x w ih =>
    obtain ⟨e,step,r,hr,rfl⟩ := (port_cons x c w _).mp hz
    obtain ⟨ds,hv,hp,hn⟩ := ih hr
    obtain ⟨sv,sp,sn⟩ := encode_step step
    refine ⟨encodeDigit x c e::ds,?_,?_,?_⟩
    · simp only [SDValue,binaryValue,sv,hv,digit]; ring
    · simp [SDPos,sp,hp,add_comm]
    · simp [SDNeg,sn,hn,add_comm]

theorem exact_balanced_binary_expansions (w : List Bool) (m : ℤ) (hm : 2 ≤ m) :
    (¬∃ D : List SDigit, SDValue D=binaryValue w ∧ SDPos D ≤ m ∧ SDNeg D ≤ m) ↔
    ∃ t : ℝ, (0 < t ∧ t < 1) ∧ ∀ z∈(Price.costs w).1, (m:ℝ) < Envelope.line z t := by
  rw [←exact_balanced_threshold w m hm]
  apply not_congr
  constructor
  · rintro ⟨D,hv,hp,hn⟩
    obtain ⟨z,hz,zp,zn⟩ := normalize_signed w false D (by simpa [bitInt] using hv)
    exact ⟨z,hz,zp.trans hp,zn.trans hn⟩
  · rintro ⟨z,hz,hp,hn⟩
    obtain ⟨D,hv,dp,dn⟩ := expansion_of_mem (w:=w) (c:=false) hz
    exact ⟨D,by simpa [bitInt] using hv,dp.trans_le hp,dn.trans_le hn⟩

end CoinSignedDual

#print axioms CoinSignedDual.normalize_signed
#print axioms CoinSignedDual.exact_balanced_binary_expansions

namespace CoinSignedDual

def lowPosMask (n : ℕ) (b c : ℕ→Bool) : Finset ℕ :=
  (Finset.range n).filter fun i => digit (b i) (c i) (c (i+1))=1

def negMask (n : ℕ) (b c : ℕ→Bool) : Finset ℕ :=
  (Finset.range n).filter fun i => digit (b i) (c i) (c (i+1))= -1

def posMask (n : ℕ) (b c : ℕ→Bool) : Finset ℕ :=
  if c n then insert n (lowPosMask n b c) else lowPosMask n b c

theorem mask_cards (n : ℕ) (b c : ℕ→Bool) :
    ((posMask n b c).card:ℤ)=posCost n b c ∧ ((negMask n b c).card:ℤ)=negCost n b c := by
  have hn : n∉lowPosMask n b c := by simp [lowPosMask]
  have hc : ((lowPosMask n b c).card:ℤ) =
      ∑ i∈Finset.range n, posDigit (b i) (c i) (c (i+1)) := by
    rw [lowPosMask,Finset.card_filter]
    push_cast
    simp [posDigit]
  constructor
  · cases h : c n <;> simp [posMask,h,hn,Finset.card_insert_of_notMem,posCost,bitInt,hc]
  · rw [negMask,Finset.card_filter]
    push_cast
    simp [negCost,negDigit]

theorem mask_difference {n : ℕ} {b c : ℕ→Bool} (h : Valid n b c) :
    (∑ i∈posMask n b c,(2:ℤ)^i) - (∑ i∈negMask n b c,(2:ℤ)^i) =
      (∑ i∈Finset.range n,(2:ℤ)^i * bitInt (b i)) + bitInt (c 0) := by
  have hp : (∑ i∈lowPosMask n b c, (2:ℤ)^i) =
      ∑ i∈Finset.range n, (2:ℤ)^i*posDigit (b i) (c i) (c (i+1)) := by
    simp [lowPosMask,posDigit,Finset.sum_filter,mul_ite]
  have hn : (∑ i∈negMask n b c, (2:ℤ)^i) =
      ∑ i∈Finset.range n,(2:ℤ)^i*negDigit (b i) (c i) (c (i+1)) := by
    simp [negMask,negDigit,Finset.sum_filter,mul_ite]
  have hm : n ∉ lowPosMask n b c := by simp [lowPosMask]
  have hfull : (∑ i∈posMask n b c,(2:ℤ)^i) =
      (∑ i∈lowPosMask n b c,(2:ℤ)^i) + (2:ℤ)^n*bitInt (c n) := by
    cases hc : c n <;> simp [posMask,hc,hm,bitInt,add_comm]
  have hd : (∑ i∈Finset.range n,(2:ℤ)^i*digit (b i) (c i) (c (i+1))) =
      (∑ i∈Finset.range n,(2:ℤ)^i*posDigit (b i) (c i) (c (i+1))) -
      (∑ i∈Finset.range n,(2:ℤ)^i*negDigit (b i) (c i) (c (i+1))) := by
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(step_costs (h i (Finset.mem_range.mp hi))).2.2,mul_sub]
  rw [hfull,hp,hn]
  have hv := carry_value n b c
  rw [hd] at hv
  linarith

theorem mask_disjoint (n : ℕ) (b c : ℕ→Bool) : Disjoint (posMask n b c) (negMask n b c) := by
  rw [Finset.disjoint_left]
  intro i hp hn
  have hh := Finset.mem_filter.mp hn
  have hlt := Finset.mem_range.mp hh.1
  have low : i∈lowPosMask n b c := by
    cases hc : c n <;> simp [posMask,hc,show i≠n by omega] at hp <;> exact hp
  have := (Finset.mem_filter.mp low).2
  omega

end CoinSignedDual

#print axioms CoinSignedDual.mask_cards
#print axioms CoinSignedDual.mask_difference
#print axioms CoinSignedDual.mask_disjoint

namespace CoinSignedDual.Envelope

def Crossing (T : Finset Cost) (m t : ℝ) : Prop :=
  (∀ z∈T, m ≤ line z t) ∧
  (∃ z∈T, line z t=m) ∧
  (∀ z∈T, line z t=m → 0 < slope z)

theorem crossing_unique {T : Finset Cost} {m t u : ℝ} (ht : Crossing T m t)
    (hu : Crossing T m u) : t=u := by
  have helper {p q : ℝ} (hp : Crossing T m p) (hq : Crossing T m q) : ¬p < q := by
    intro hlt
    obtain ⟨z,hz,he⟩ := hq.2.1
    have hpos := hq.2.2 z hz he
    have hweak := hp.1 z hz
    have hprod := mul_pos (sub_pos.mpr hlt) hpos
    dsimp [line] at he hweak
    nlinarith
  exact le_antisymm (le_of_not_gt (helper hu ht)) (le_of_not_gt (helper ht hu))

def rootPrice (m : ℤ) (z : Cost) : ℚ := ((m-z.2 : ℤ):ℚ) / ((z.1-z.2 : ℤ):ℚ)

theorem crossing_of_separator {T : Finset Cost} {m : ℤ} {t : ℝ}
    (ht : 0 < t ∧ t < 1) (hm : 0 < m)
    (hord : ∃ z∈T, z.2=0)
    (hmark : ∀ z∈T, (m:ℝ) < line z t) :
    ∃ q : ℚ, (0 < q ∧ q < 1) ∧ Crossing T m q := by
  classical
  let S := T.filter fun z => 0 < z.1-z.2
  obtain ⟨r,hr,hrn⟩ := hord
  have hpr := hmark r hr
  have hrr : 0 < r.1-r.2 := by
    by_contra hh
    have hh' : slope r ≤ 0 := by unfold slope; exact_mod_cast (le_of_not_gt hh)
    have he := mul_nonpos_of_nonneg_of_nonpos ht.1.le hh'
    unfold line at hpr
    rw [hrn,Int.cast_zero,zero_add] at hpr
    have hv : (0:ℝ) < m := by exact_mod_cast hm
    linarith
  have hrs : r∈S := Finset.mem_filter.mpr ⟨hr,hrr⟩
  obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image S (rootPrice m) ⟨r,hrs⟩
  let q:=rootPrice m z
  have root_line {v : Cost} (hv : v∈S) : line v (rootPrice m v)=(m:ℝ) := by
    obtain ⟨_,hv'⟩ := Finset.mem_filter.mp hv
    have hne : (v.1:ℝ)-v.2≠0 := by exact_mod_cast (ne_of_gt hv')
    unfold line slope rootPrice
    push_cast
    field_simp [hne] <;> ring
  have hz' := (Finset.mem_filter.mp hz).1
  have hzpos : (0:ℝ) < slope z := by unfold slope; exact_mod_cast (Finset.mem_filter.mp hz).2
  have hqline : line z q = m := root_line hz
  have hqt : (q:ℝ) < t := by
    have h:=hmark z hz'
    by_contra hnot
    have := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hnot)) (le_of_lt hzpos)
    unfold line at hqline h
    nlinarith
  have hqr : 0 < rootPrice m r := by
    have hposInt : (0:ℤ) < m-r.2 := by omega
    exact div_pos (by exact_mod_cast hposInt) (by exact_mod_cast hrr)
  have hq0 : 0 < q := lt_of_lt_of_le hqr (hmax r hrs)
  have hw {v : Cost} (hv : v∈T) (hn : slope v ≤ 0) : (m:ℝ) < line v q := by
    have h:=hmark v hv
    have hh:=mul_nonpos_of_nonneg_of_nonpos (le_of_lt (sub_pos.mpr hqt)) hn
    unfold line at h ⊢
    nlinarith
  refine ⟨q,⟨hq0,by exact_mod_cast (lt_trans hqt ht.2)⟩,?_,⟨z,hz',hqline⟩,?_⟩
  · intro v hv
    by_cases hp : 0 < slope v
    · have hs : v∈S := Finset.mem_filter.mpr ⟨hv,by unfold slope at hp; exact_mod_cast hp⟩
      have hle : (rootPrice m v:ℝ) ≤ (q:ℝ) := by exact_mod_cast hmax v hs
      have h:=root_line hs
      have hh:=mul_nonneg (sub_nonneg.mpr hle) hp.le
      unfold line at h ⊢
      nlinarith
    · exact (hw hv (le_of_not_gt hp)).le
  · intro v hv he
    by_contra hn
    have := hw hv (le_of_not_gt hn)
    linarith

end CoinSignedDual.Envelope

#print axioms CoinSignedDual.Envelope.crossing_unique
#print axioms CoinSignedDual.Envelope.crossing_of_separator

namespace CoinSignedDual.Price

theorem word_terms (w : List Bool) :
  (∀ z∈(costs w).1, z.1+z.2 ≤ (w.length:ℤ)+1) ∧
  (∀ z∈(costs w).2, z.1+z.2 ≤ (w.length:ℤ)+1) := by
  induction w with
  | nil => simp [costs]
  | cons b w ih =>
    have hm : ∀ z∈midCost (costs w).1 (costs w).2, z.1+z.2 ≤ (w.length:ℤ)+2 := by
      intro z hz
      rcases Finset.mem_union.mp hz with h|h
      · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
        have := ih.1 p hp
        dsimp; omega
      · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
        have := ih.2 p hp
        dsimp; omega
    cases b <;> simp only [costs,List.length_cons,Nat.cast_add,Nat.cast_one,
      Bool.false_eq_true,↓reduceIte] <;> constructor
    · intro z hz; have := ih.1 z hz; omega
    · intro z hz; have := hm z hz; omega
    · intro z hz; have := hm z hz; omega
    · intro z hz; have := ih.2 z hz; omega

theorem crossing_fraction_bound {a d m : ℤ} (ha : 0 < a) (had : a < d)
    (hc : IsCoprime d a) (w : List Bool) {z : Cost} (hz : z∈(costs w).1)
    (he : charge a d z=d*m) (hs : 0 < slope z) : d ≤ (w.length:ℤ)+1 ∧ a ≤ m := by
  obtain ⟨p,n⟩ := z
  dsimp [charge] at he
  dsimp [slope] at hs
  have hpn := (word_shape w).left _ hz
  have hlen := (word_terms w).1 _ hz
  dsimp at hpn hlen
  have hdiv : d∣p-n := by
    apply hc.dvd_of_dvd_mul_left
    refine ⟨m-n,?_⟩
    linear_combination he
  obtain ⟨k,hk⟩ := hdiv
  have hdk : 0 < d*k := by omega
  have hkpos : 0 < k := pos_of_mul_pos_right hdk (by omega)
  have hz0 : d*(n+a*k-m) = 0 := by linear_combination he - a*hk
  have heq : n+a*k=m := by rcases mul_eq_zero.mp hz0 with h|h <;> omega
  have hmul := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (le_of_lt ha)
  have hdle := Int.le_of_dvd hs ⟨k,hk⟩
  constructor <;> omega

end CoinSignedDual.Price

#print axioms CoinSignedDual.Price.crossing_fraction_bound

namespace CoinSignedDual.Price

def addCost (x y : Cost) : Cost := (x.1+y.1,x.2+y.2)
def subCost (x y : Cost) : Cost := (x.1-y.1,x.2-y.2)
def ePos : Cost := (1,0)
def eNeg : Cost := (0,1)

def LexLE (a d : ℤ) (x y : Cost) : Prop :=
  charge a d x < charge a d y ∨ (charge a d x=charge a d y ∧ slope x ≤ slope y)

instance (a d : ℤ) (x y : Cost) : Decidable (LexLE a d x y) := by unfold LexLE; infer_instance

def lexChoose (a d : ℤ) (x y : Cost) : Cost :=
  if LexLE a d x y then x else y

theorem lex_refl (a d : ℤ) (x : Cost) : LexLE a d x x := Or.inr ⟨rfl,le_rfl⟩
theorem lex_total (a d : ℤ) (x y : Cost) : LexLE a d x y ∨ LexLE a d y x := by
  dsimp [LexLE]; omega
theorem lex_trans {a d : ℤ} {x y z : Cost} (h : LexLE a d x y) (k : LexLE a d y z) :
    LexLE a d x z := by dsimp [LexLE] at *; omega

theorem charge_add (a d : ℤ) (x y : Cost) : charge a d (addCost x y)=charge a d x+charge a d y := by
  unfold charge addCost; dsimp; ring

theorem slope_add (x y : Cost) : slope (addCost x y)=slope x+slope y := by
  unfold slope addCost; dsimp; ring

theorem lex_translate (a d : ℤ) (x y z : Cost) :
    LexLE a d (addCost x z) (addCost y z) ↔ LexLE a d x y := by
  simp only [LexLE,charge_add,slope_add]; omega

theorem add_comm_cost (x y : Cost) : addCost x y=addCost y x := by
  apply Prod.ext <;> simp [addCost,add_comm]

theorem choose_translate (a d : ℤ) (x r s : Cost) :
    lexChoose a d (addCost x r) (addCost x s) = addCost x (lexChoose a d r s) := by
  have hc : LexLE a d (addCost x r) (addCost x s) ↔ LexLE a d r s := by
    rw [add_comm_cost x r,add_comm_cost x s]; exact lex_translate a d r s x
  by_cases h : LexLE a d r s
  · simp [lexChoose,h,hc.mpr h]
  · simp [lexChoose,h,mt hc.mp h]

def LexBest (a d : ℤ) (T : Finset Cost) (x : Cost) : Prop :=
  x∈T ∧ ∀y∈T, LexLE a d x y

theorem best_singleton (a d : ℤ) (x : Cost) : LexBest a d {x} x := by
  refine ⟨by simp,?_⟩
  simpa using lex_refl a d x

theorem best_shift {a d : ℤ} {T : Finset Cost} {x : Cost} (h : LexBest a d T x) (z : Cost) :
    LexBest a d (shiftCost T z.1 z.2) (addCost x z) := by
  refine ⟨Finset.mem_image.mpr ⟨x,h.1,rfl⟩,?_⟩
  intro q hq
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
  exact (lex_translate a d x r z).mpr (h.2 r hr)

theorem best_union {a d : ℤ} {U V : Finset Cost} {x y : Cost}
    (hu : LexBest a d U x) (hv : LexBest a d V y) : LexBest a d (U∪V) (lexChoose a d x y) := by
  by_cases h : LexLE a d x y
  · have he : lexChoose a d x y=x := if_pos h
    rw [he]; refine ⟨Finset.mem_union_left _ hu.1,?_⟩
    intro z hz
    rcases Finset.mem_union.mp hz with a'|b'
    · exact hu.2 z a'
    · exact lex_trans h (hv.2 z b')
  · have he : lexChoose a d x y=y := if_neg h
    have h' := (lex_total a d x y).resolve_left h
    rw [he]; refine ⟨Finset.mem_union_right _ hv.1,?_⟩
    intro z hz
    rcases Finset.mem_union.mp hz with a'|b'
    · exact lex_trans h' (hu.2 z a')
    · exact hv.2 z b'

/-- The first component is the optimizer for the current integer, the second is the
vector from that optimizer to the optimizer of its successor. -/
def lexStep (a d : ℤ) (b : Bool) (state : Cost × Cost) : Cost × Cost :=
  let k := lexChoose a d ePos (addCost state.2 eNeg)
  if b then (addCost state.1 k,subCost state.2 k) else (state.1,k)

def lexState (a d : ℤ) : List Bool → Cost × Cost
  | [] => ((0,0),(1,0))
  | b::w => lexStep a d b (lexState a d w)

theorem lexState_best (a d : ℤ) (w : List Bool) :
    LexBest a d (costs w).1 (lexState a d w).1 ∧
    LexBest a d (costs w).2 (addCost (lexState a d w).1 (lexState a d w).2) := by
  induction w with
  | nil => exact ⟨best_singleton _ _ _,best_singleton _ _ _⟩
  | cons b w ih =>
    let x:=(lexState a d w).1
    let y:=(lexState a d w).2
    let k:=lexChoose a d ePos (addCost y eNeg)
    have hh := best_union (best_shift ih.1 ePos) (best_shift ih.2 eNeg)
    have he : addCost (addCost x y) eNeg = addCost x (addCost y eNeg) := by
      apply Prod.ext <;> simp [addCost,add_assoc]
    change LexBest a d (midCost (costs w).1 (costs w).2)
      (lexChoose a d (addCost x ePos) (addCost (addCost x y) eNeg)) at hh
    rw [he,choose_translate] at hh
    have hsum : addCost (addCost x k) (subCost y k)=addCost x y := by
      apply Prod.ext <;> dsimp [addCost,subCost] <;> omega
    cases b
    · exact ⟨ih.1,hh⟩
    · refine ⟨hh,?_⟩
      change LexBest a d (costs w).2 (addCost (addCost x k) (subCost y k))
      rw [hsum]
      exact ih.2

theorem lex_cross_iff {a d m : ℤ} {t : ℝ} (hd : 0 < d) (ht : t*(d:ℝ)=a)
    (w : List Bool) : Envelope.Crossing (costs w).1 m t ↔
    charge a d (lexState a d w).1=d*m ∧ 0 < slope (lexState a d w).1 := by
  let k:=(lexState a d w).1
  have best := (lexState_best a d w).1
  have hdr : 0 < (d:ℝ) := by exact_mod_cast hd
  have weak (z : Cost) (hz : z∈(costs w).1) : charge a d k ≤ charge a d z := by
    have hh : LexLE a d k z := best.2 z hz
    dsimp [LexLE] at hh
    omega
  have hs (z : Cost) : (slope z:ℝ)=Envelope.slope z := by simp [slope,Envelope.slope]
  have zero (z : Cost) : charge a d z=d*m ↔ Envelope.line z t=m := by
    have h := scaled_price ht z
    constructor
    · intro he
      have h' : (charge a d z:ℝ)=(d:ℝ)*m := by exact_mod_cast he
      exact mul_left_cancel₀ (ne_of_gt hdr) (h.trans h')
    · intro he
      rw [he] at h
      exact_mod_cast h.symm
  constructor
  · rintro ⟨hmin,⟨z,hz,he⟩,hpos⟩
    have hh := weak z hz
    have hv := hmin k best.1
    have hc : d*m ≤ charge a d k := by
      exact_mod_cast (show (d:ℝ)*m ≤ (charge a d k:ℝ) by
        rw [←scaled_price ht k]; exact mul_le_mul_of_nonneg_left hv hdr.le)
    have eqk : charge a d k=d*m := le_antisymm (hh.trans_eq ((zero z).mpr he)) hc
    exact ⟨eqk,by exact_mod_cast (show (0:ℝ) < (slope k:ℝ) by rw [hs]; exact hpos _ best.1 ((zero k).mp eqk))⟩
  · rintro ⟨hval,hslope⟩
    refine ⟨?_,⟨k,best.1,(zero k).mp hval⟩,?_⟩
    · intro z hz
      have hv : d*m ≤ charge a d z := hval.symm.trans_le (weak z hz)
      apply (mul_le_mul_iff_right₀ hdr).mp
      rw [scaled_price ht z]
      exact_mod_cast hv
    · intro z hz he
      have hle:=best.2 z hz
      have he' := (zero z).mpr he
      dsimp only [LexLE] at hle
      have hzpos : 0 < slope z := by omega
      rw [←hs]; exact_mod_cast hzpos

end CoinSignedDual.Price

#print axioms CoinSignedDual.Price.lex_cross_iff
#print axioms CoinSignedDual.Price.lexState_best

namespace CoinSignedDual

def wordBad (w : List Bool) (m : ℤ) : Prop :=
  ¬∃ z ∈ (Price.costs w).1, z.1 ≤ m ∧ z.2 ≤ m

def crossesAt (w : List Bool) (m : ℤ) (q : ℚ) : Prop :=
  let k := (Price.lexState q.num q.den w).1
  Price.charge q.num q.den k=(q.den:ℤ)*m ∧ 0 < Price.slope k

theorem rational_charge (q : ℚ) : (q:ℝ)*(q.den:ℝ)=(q.num:ℝ) := by
  apply (eq_div_iff (by exact_mod_cast q.den_nz : (q.den:ℝ)≠0)).mp
  exact Rat.cast_def q

theorem rational_crossing (w : List Bool) (m : ℤ) (q : ℚ) :
    Envelope.Crossing (Price.costs w).1 m q ↔ crossesAt w m q := by
  exact Price.lex_cross_iff (by exact_mod_cast q.den_pos) (by exact_mod_cast rational_charge q) w

theorem crossing_bad {w : List Bool} {m : ℤ} {q : ℚ} (hq : 0 < q ∧ q < 1)
    (hc : crossesAt w m q) : wordBad w m := by
  intro ⟨z,hz,hp,hn⟩
  obtain ⟨hmin,_,hact⟩ := (rational_crossing w m q).mpr hc
  have hzmin := hmin z hz
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq.1
  have hq1 : (q:ℝ) < 1 := by exact_mod_cast hq.2
  have hpr : (z.1:ℝ) ≤ m := by exact_mod_cast hp
  have hnr : (z.2:ℝ) ≤ m := by exact_mod_cast hn
  have he : Envelope.line z (q:ℝ)=(m:ℝ) := by
    apply le_antisymm _ hzmin
    unfold Envelope.line Envelope.slope
    nlinarith [mul_nonneg (sub_nonneg.mpr hpr) hq0.le,
      mul_nonneg (sub_nonneg.mpr hnr) (sub_nonneg.mpr hq1.le)]
  have hs:=hact z hz he
  unfold Envelope.line at he
  have hpos := mul_pos (sub_pos.mpr hq1) hs
  unfold Envelope.slope at hs he hpos
  nlinarith

theorem bad_unique_crossing (w : List Bool) (m : ℤ) (hm : 2 ≤ m) :
    wordBad w m ↔ ∃! q : ℚ, (0 < q ∧ q < 1) ∧ (q.den:ℤ) ≤ (w.length:ℤ)+1 ∧
          q.num ≤ m ∧ crossesAt w m q := by
  constructor
  · intro hb
    obtain ⟨t,ht,hmark⟩ := (exact_balanced_threshold w m hm).mp hb
    obtain ⟨q,hq,hc⟩ := Envelope.crossing_of_separator ht (by omega : 0 < m)
      (word_shape w).ordinary hmark
    have hd : (0:ℤ) < q.den := by exact_mod_cast q.den_pos
    have hq0 : (0:ℝ) < q := by exact_mod_cast hq.1
    have hq1 : (q:ℝ) < 1 := by exact_mod_cast hq.2
    have haa : 0 < q.num := by
      have := mul_pos hq0 (by exact_mod_cast hd : (0:ℝ) < q.den)
      rw [rational_charge] at this
      exact_mod_cast this
    have hdd : q.num < (q.den:ℤ) := by
      have h := mul_lt_mul_of_pos_right hq1 (by exact_mod_cast hd : (0:ℝ) < q.den)
      rw [rational_charge,one_mul] at h
      exact_mod_cast h
    have hcp : IsCoprime (q.den:ℤ) q.num := by
      apply Int.isCoprime_iff_nat_coprime.mpr
      simpa using q.reduced.symm
    have chk := (rational_crossing w m q).mp hc
    have hk := (Price.lexState_best q.num q.den w).1.1
    obtain ⟨hdlen,hanum⟩ := Price.crossing_fraction_bound haa hdd hcp w hk chk.1 chk.2
    refine ⟨q,⟨hq,hdlen,hanum,chk⟩,?_⟩
    intro r hr
    have he:=Envelope.crossing_unique ((rational_crossing w m r).mpr hr.2.2.2) hc
    exact_mod_cast he
  · rintro ⟨q,hq,_⟩
    exact crossing_bad hq.1 hq.2.2.2

end CoinSignedDual

#print axioms CoinSignedDual.bad_unique_crossing

namespace CoinSignedDual

def admissiblePrice (m : ℤ) (l : ℕ) (q : ℚ) : Prop :=
  (0 < q ∧ q < 1) ∧ (q.den:ℤ) ≤ (l:ℤ)+1 ∧ q.num ≤ m

instance (m : ℤ) (l : ℕ) (q : ℚ) : Decidable (admissiblePrice m l q) := by
  unfold admissiblePrice; infer_instance

def priceList (m : ℤ) (l : ℕ) : Finset ℚ :=
  (((Finset.range (m.toNat+1)).product (Finset.range (l+2))).image
    (fun nd : ℕ×ℕ => (nd.1:ℚ)/(nd.2:ℚ))).filter (admissiblePrice m l)

theorem priceList_spec (m : ℤ) (l : ℕ) (q : ℚ) :
    q∈priceList m l ↔ admissiblePrice m l q := by
  constructor
  · intro h; exact (Finset.mem_filter.mp h).2
  · intro h
    refine Finset.mem_filter.mpr ⟨?_,h⟩
    obtain ⟨hdom,hden,hbound⟩ := h
    have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hdom.1.le
    refine Finset.mem_image.mpr ⟨(q.num.toNat,q.den),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by dsimp; omega),Finset.mem_range.mpr (by dsimp; omega)⟩,?_⟩
    dsimp
    have he : (q.num.toNat:ℤ)=q.num := Int.toNat_of_nonneg hnum
    have hqq : (q.num.toNat:ℚ)=(q.num:ℚ) := by exact_mod_cast he
    rw [hqq]
    exact q.num_div_den

def binaryWords : ℕ → Finset (List Bool)
  | 0 => {[]}
  | l+1 => (binaryWords l).image (false::·) ∪ (binaryWords l).image (true::·)

theorem mem_binaryWords {w : List Bool} {l : ℕ} : w∈binaryWords l ↔ w.length=l := by
  induction l generalizing w with
  | zero => cases w <;> simp [binaryWords]
  | succ l ih =>
    cases w with
    | nil => simp [binaryWords]
    | cons b w => cases b <;> simp [binaryWords,ih]

instance (w : List Bool) (m : ℤ) : Decidable (wordBad w m) := by unfold wordBad; infer_instance
instance (w : List Bool) (m : ℤ) (q : ℚ) : Decidable (crossesAt w m q) := by unfold crossesAt; infer_instance

def badCount (l : ℕ) (m : ℤ) : ℕ := ∑ w∈binaryWords l, if wordBad w m then 1 else 0

def crossingCount (l : ℕ) (m : ℤ) (q : ℚ) : ℕ :=
  ∑ w∈binaryWords l, if crossesAt w m q then 1 else 0

theorem indicator_decomposition (w : List Bool) (m : ℤ) (hm : 2 ≤ m) :
    (if wordBad w m then 1 else 0 : ℕ)=
      ∑ q∈priceList m w.length, if crossesAt w m q then 1 else 0 := by
  classical
  by_cases hb : wordBad w m
  · obtain ⟨q,hq,hun⟩ := (bad_unique_crossing w m hm).mp hb
    have hmem := (priceList_spec m w.length q).mpr ⟨hq.1,hq.2.1,hq.2.2.1⟩
    rw [Finset.sum_eq_single q]
    · simp [hb,hq.2.2.2]
    · intro r hr hne
      have dom := (priceList_spec m w.length r).mp hr
      have hno : ¬crossesAt w m r :=
        fun h => hne (hun r ⟨dom.1,dom.2.1,dom.2.2,h⟩)
      simp [hno]
    · simp [hmem]
  · rw [if_neg hb]
    symm
    apply Finset.sum_eq_zero
    intro q hq
    have hno : ¬crossesAt w m q := fun hc =>
      hb (crossing_bad ((priceList_spec _ _ _).mp hq).1 hc)
    simp [hno]

theorem count_by_disjoint_crossings (l : ℕ) (m : ℤ) (hm : 2 ≤ m) :
    badCount l m=∑ q∈priceList m l, crossingCount l m q := by
  unfold badCount crossingCount
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w hw
  simpa only [(mem_binaryWords.mp hw)] using indicator_decomposition w m hm

end CoinSignedDual

#print axioms CoinSignedDual.count_by_disjoint_crossings

namespace CoinSignedDual

abbrev LexState := Price.Cost × Price.Cost

def startLex : LexState := ((0,0),(1,0))

def inspect (q : ℚ) (m : ℤ) (s : LexState) : ℕ :=
  if Price.charge q.num q.den s.1=(q.den:ℤ)*m ∧ 0 < Price.slope s.1 then 1 else 0

def advance (q : ℚ) (f : LexState → ℕ) (s : LexState) : ℕ :=
  f (Price.lexStep q.num q.den false s)+f (Price.lexStep q.num q.den true s)

def iteratePayments (q : ℚ) : ℕ → (LexState → ℕ) → LexState → ℕ
  | 0, f => f
  | n+1, f => iteratePayments q n (advance q f)

theorem all_words_step (l : ℕ) (f : List Bool → ℕ) :
    (∑ w∈binaryWords (l+1),f w) =
      ∑ w∈binaryWords l, (f (false::w)+f (true::w)) := by
  classical
  have disj : Disjoint ((binaryWords l).image (false::·)) ((binaryWords l).image (true::·)) := by
    rw [Finset.disjoint_left]
    intro z h₁ h₂
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨y,_,hy⟩ := Finset.mem_image.mp h₂
    cases hy
  rw [binaryWords,Finset.sum_union disj,Finset.sum_add_distrib]
  congr 1 <;> apply Finset.sum_image <;> rintro a _ b _ h <;> simpa using h

theorem lex_count_semantics (q : ℚ) (l : ℕ) (f : LexState → ℕ) :
    (∑ w∈binaryWords l, f (Price.lexState q.num q.den w))=iteratePayments q l f startLex := by
  induction l generalizing f with
  | zero => simp [binaryWords,Price.lexState,iteratePayments,startLex]
  | succ l ih => rw [all_words_step]; exact ih (advance q f)

theorem count_transfer (q : ℚ) (l : ℕ) (m : ℤ) :
    crossingCount l m q=iteratePayments q l (inspect q m) startLex := by
  simpa [crossingCount,crossesAt,inspect] using lex_count_semantics q l (inspect q m)

theorem transfer_sum_eq_bad (l : ℕ) (m : ℤ) (hm : 2 ≤ m) :
    badCount l m=∑ q∈priceList m l, iteratePayments q l (inspect q m) startLex := by
  rw [count_by_disjoint_crossings l m hm]
  exact Finset.sum_congr rfl (fun q _ => count_transfer q l m)

end CoinSignedDual

#print axioms CoinSignedDual.transfer_sum_eq_bad
