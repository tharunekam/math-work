module
prelude
public import CapSound
public import FinalForest
@[expose] public section
namespace WitegPruneArithmetic

def headerFixed (h : Header) : Ratio :=
  ((factor (2^128)).mul (factor (h.w^32))).mul (factor ((2^h.zExp)^2))

def headerTail (h : Header) : Ratio :=
  let Z := 2^h.zExp
  let K := max 100 (Z.log2+13)
  let I := max 5 ((Z.log2+13)/h.w.log2)
  let inv := (List.range (I+1)).foldl (fun a i => a.add ⟨1,h.w^i⟩) (⟨0,1⟩ : Ratio)
  let total : Ratio := ⟨h.w,h.w-1⟩
  let raw := ((⟨2*h.w,(h.w-1)*(Z-1)⟩ : Ratio).add
    ((⟨2,1⟩ : Ratio).mul (total.sub inv))).add ((⟨2,2^K⟩ : Ratio).mul inv)
  raw.sub (if h.residue then ⟨1365,1024*Z⟩ else ⟨0,1⟩)

def omittedPrice (h : Header) : Ratio :=
  let tail := headerTail h
  ⟨tail.den,tail.den-tail.num⟩

theorem header_fixed_price {h : Header} (c : checkHeader h = true) :
    h.baseTail.eqv ((headerFixed h).mul (omittedPrice h)) = true :=
  (Bool.and_eq_true_iff.mp c).2

theorem header_positive {h : Header} (c : checkHeader h = true) :
    h.baseTail.pos = true ∧ h.terminals.all (·>1) = true ∧ (headerTail h).lt Ratio.one = true := by
  obtain ⟨before,_⟩ := Bool.and_eq_true_iff.mp c
  obtain ⟨before,terms⟩ := Bool.and_eq_true_iff.mp before
  obtain ⟨before,bas⟩ := Bool.and_eq_true_iff.mp before
  exact ⟨bas,terms,(Bool.and_eq_true_iff.mp before).2⟩

/-- Select the actual Forest configuration represented by a numeric header. -/
def runtimeConfig (h : Header) : WitegForest.Config :=
  WitegForest.makeConfig h.w h.zExp (if h.residue then .sixHoles else .ordinary)

/-- The explicit product of the actual stored fixed rational and actual stored
omitted-terminal price. Neither the search nor the terminal list is evaluated. -/
def runtimeFixedPrice (h : Header) : Ratio :=
  let c := runtimeConfig h
  ⟨c.base.num*c.tailCap.num,c.base.den*c.tailCap.den⟩

#print axioms header_fixed_price
end WitegPruneArithmetic
