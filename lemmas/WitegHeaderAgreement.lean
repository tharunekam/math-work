prelude
import WitegConfigBudget
import WitegPruneArithmetic
import Init.Data.Bool
import Init.Data.List.Lemmas

namespace WitegHeaderAgreement
open WitegForest
open WitegPruneArithmetic (Ratio Header)
abbrev Rep (x : Fraction) (y : Ratio) : Prop := Fraction.Represents x y.num y.den

private theorem literal {n d : Nat} (hd : 0 < d) : Rep ⟨n,d⟩ ⟨n,d⟩ := ⟨hd,hd,rfl⟩
private theorem add {x y : Fraction} {a b : Ratio} (h : Rep x a) (j : Rep y b) :
    Rep (x.add y) (a.add b) := Fraction.add_rep h j
private theorem sub {x y : Fraction} {a b : Ratio} (h : Rep x a) (j : Rep y b) :
    Rep (x.sub y) (a.sub b) := Fraction.sub_rep h j
private theorem mul {x y : Fraction} {a b : Ratio} (h : Rep x a) (j : Rep y b) :
    Rep (x.mul y) (a.mul b) := Fraction.mul_rep h j

theorem lt_eq {x y : Fraction} {a b : Ratio} (h : Rep x a) (j : Rep y b) :
    x.lt y = a.lt b := by
  apply Bool.eq_iff_iff.mpr
  simpa only [Ratio.lt,decide_eq_true_eq] using Fraction.lt_iff h j

def inv (w Z : Nat) : Ratio := (List.range (ConfigBudget.iLimit w Z+1)).foldl
  (fun a i => a.add ⟨1,w^i⟩) (⟨0,1⟩ : Ratio)

private theorem fold_inv (w : Nat) (hp : 0 < w) (xs : List Nat)
    {x : Fraction} {a : Ratio} (h : Rep x a) :
    Rep (xs.foldl (fun b i => b.add ⟨1,w^i⟩) x)
      (xs.foldl (fun b i => b.add ⟨1,w^i⟩) a) := by
  induction xs generalizing x a with
  | nil => exact h
  | cons i xs ih => exact ih (add h (literal (Nat.pow_pos hp)))

theorem inverse_rep (w Z : Nat) (hp : 0 < w) : Rep (ConfigBudget.inverseSum w Z) (inv w Z) := by
  unfold ConfigBudget.inverseSum ConfigBudget.powers
  rw [List.foldl_map]
  exact fold_inv w hp _ (literal (by decide))

def total (w : Nat) : Ratio := ⟨w,w-1⟩
def raw (w Z : Nat) : Ratio :=
  ((⟨2*w,(w-1)*(Z-1)⟩ : Ratio).add
    ((⟨2,1⟩ : Ratio).mul ((total w).sub (inv w Z)))).add
    ((⟨2,2^(ConfigBudget.kLimit Z)⟩ : Ratio).mul (inv w Z))

theorem raw_rep (w Z : Nat) (hw : 1 < w) (hZ : 1 < Z) :
    Rep (ConfigBudget.raw w Z) (raw w Z) := by
  have hi := inverse_rep w Z (by omega)
  have a : Rep (ConfigBudget.infinite w) (total w) := literal (by omega : 0 < w-1)
  exact add (add (literal (Nat.mul_pos (by omega) (by omega))) (mul (literal (by decide)) (sub a hi)))
    (mul (literal (Nat.two_pow_pos _)) hi)

def headerMode (b : Bool) : Mode := if b then .sixHoles else .ordinary
def correction (Z : Nat) (b : Bool) : Ratio := if b then ⟨1365,1024*Z⟩ else ⟨0,1⟩

theorem correction_rep (Z : Nat) (h : 0 < Z) (b : Bool) :
    Rep (ConfigBudget.correction Z (headerMode b)) (correction Z b) := by
  cases b with
  | false => exact literal (by decide)
  | true => exact literal (Nat.mul_pos (by decide) h)

def tail (w Z : Nat) (b : Bool) : Ratio := (raw w Z).sub (correction Z b)

theorem tail_rep (w Z : Nat) (hw : 1 < w) (hZ : 1 < Z) (b : Bool) :
    Rep ((ConfigBudget.raw w Z).sub (ConfigBudget.correction Z (headerMode b))) (tail w Z b) :=
  sub (raw_rep w Z hw hZ) (correction_rep Z (by omega) b)

/-- The finite certificate header validates the Boolean guards of the
normalized search configuration, with both residue modes covered. -/
theorem valid_of_header (h : Header) (good : WitegPruneArithmetic.checkHeader h = true) :
    (makeConfig h.w h.zExp (headerMode h.residue)).valid = true := by
  let Z := 2^h.zExp
  change (decide (h.w>1) && decide (Z>1) && !((total h.w).lt (inv h.w Z)) &&
    (correction Z h.residue).lt (raw h.w Z) && (tail h.w Z h.residue).lt Ratio.one &&
    h.baseTail.pos && h.terminals.all (· > 1) && _) = true at good
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,and_assoc] at good
  obtain ⟨hw,hZ,order,cor,small,_⟩ := good
  apply (ConfigBudget.valid_iff ..).mpr
  change 1<h.w ∧ 1<Z ∧ _ ∧ _ ∧ _
  have tr : Rep (ConfigBudget.infinite h.w) (total h.w) := literal (by omega)
  have unit : Rep Fraction.one Ratio.one := literal (by decide)
  exact ⟨hw,hZ,(lt_eq tr (inverse_rep h.w Z (by omega))).trans order,
    (lt_eq (correction_rep Z (by omega) _) (raw_rep _ _ hw hZ)).trans cor,
    (lt_eq (tail_rep _ _ hw hZ _) unit).trans small⟩


private theorem tail_inverse_rep {x : Fraction} {r : Ratio} (h : Rep x r)
    (small : r.lt Ratio.one = true) : Rep (Fraction.tailMultiplier x) ⟨r.den,r.den-r.num⟩ := by
  have rs : r.num < r.den := by simpa [Ratio.lt,Ratio.one] using small
  have unit : Rep Fraction.one Ratio.one := literal (by decide)
  have xs : x.num < x.den := by simpa [Fraction.lt,Fraction.one] using (lt_eq h unit).trans small
  refine ⟨by change 0 < x.den-x.num; omega, by change 0 < r.den-r.num; omega, ?_⟩
  change x.den*(r.den-r.num) = r.den*(x.den-x.num)
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm x.den r.den,Nat.mul_comm x.den r.num,
    ← h.cross,Nat.mul_comm x.num r.den]

def fixed (w Z : Nat) : Ratio :=
  (((WitegPruneArithmetic.factor (2^128)).mul (WitegPruneArithmetic.factor (w^32))).mul
    (WitegPruneArithmetic.factor (Z^2)))

private theorem factor_rep (p : Nat) (h : 0 < p) :
    Rep (WitegForest.factor p) (WitegPruneArithmetic.factor p) := literal h

private theorem base_rep (w e : Nat) (mode : Mode) (hw : 0 < w) :
    Rep (makeConfig w e mode).base (fixed w (2^e)) := by
  let a := WitegPruneArithmetic.factor (2^128)
  have unit : Rep Fraction.one Ratio.one := literal (by decide)
  have eq : Ratio.one.mul a = a := by cases a; simp [Ratio.mul,Ratio.one]
  have s := mul (mul (mul unit (factor_rep (2^128) (Nat.two_pow_pos _)))
    (factor_rep (w^32) (Nat.pow_pos hw))) (factor_rep ((2^e)^2) (Nat.pow_pos (Nat.two_pow_pos _)))
  change Rep (makeConfig w e mode).base (((Ratio.one.mul a).mul _).mul _) at s
  rw [eq] at s
  exact s

/-- The cached base-and-tail product used by each exact pruning observation
represents exactly the same rational as the normalized search configuration. -/
theorem baseTail_rep_of_header (h : Header) (good : WitegPruneArithmetic.checkHeader h = true) :
    let c := makeConfig h.w h.zExp (headerMode h.residue)
    Rep (c.base.mul c.tailCap) h.baseTail := by
  let Z := 2^h.zExp
  let t := tail h.w Z h.residue
  let u : Ratio := (fixed h.w Z).mul ⟨t.den,t.den-t.num⟩
  change (decide (h.w>1) && decide (Z>1) && !((total h.w).lt (inv h.w Z)) &&
    (correction Z h.residue).lt (raw h.w Z) && t.lt Ratio.one &&
    h.baseTail.pos && h.terminals.all (· > 1) && h.baseTail.eqv u) = true at good
  simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] at good
  obtain ⟨hw,hZ,_,_,small,hpos,_,heq⟩ := good
  have hden : 0 < h.baseTail.den := by
    exact (show 0 < h.baseTail.num ∧ 0 < h.baseTail.den by simpa [Ratio.pos] using hpos).2
  have prod := mul (base_rep h.w h.zExp (headerMode h.residue) (by omega))
    (tail_inverse_rep (tail_rep h.w Z hw hZ _) small)
  have eql : h.baseTail.num*u.den = u.num*h.baseTail.den := by simpa [Ratio.eqv] using heq
  exact Fraction.transfer prod hden eql.symm

end WitegHeaderAgreement
