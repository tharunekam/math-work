module
prelude
public import PaletteCubicClearing
public import PaletteFailureMoment
public import Init.Data.Nat.Coprime

@[expose] public section
namespace Erdos41.PaletteFailureFaces
open HereditaryPaletteEnergy PalettePeriods PaletteProductTest PaletteGridNorm PaletteZeroDensity PaletteCubicClearing

structure Panel where
  r : Residues Nat
  base : Nat
  tilt : Nat

def hi (p : Panel) := modulus p.r*p.r.toPalette.axis.factor
def lo (p : Panel) := p.r.toPalette.axis.support^2*(p.r.a+p.r.b)
def den (p : Panel) := 3*hi p
def num (p : Panel) := 2*hi p+lo p

def total (f : Panel → Nat) : List Panel → Nat
  | [] => 1
  | p::ps => f p*total f ps

def periods := total (fun p => modulus p.r)
def independent (ps : List Panel) := ps.Pairwise (fun p t => Nat.Coprime (modulus p.r) (modulus t.r))

def hit (p : Panel) (x : Nat) : Bool := decide ((modulus p.r:Int)∣(x:Int)-(p.r.residue x).val)

def test (p : Panel) : PaletteFailureMoment.Test Nat := ⟨⟨p.base,p.tilt,hit p⟩,num p,den p⟩

private theorem local_id (p : Panel) : hi p=lo p+p.r.b^2 := by
  change (p.r.a+p.r.b+1)*((p.r.a+1)*p.r.a+p.r.b)=(p.r.a+1)^2*(p.r.a+p.r.b)+p.r.b^2
  grind

theorem cert (ps : List Panel) : total lo ps*(total den ps)^3≤total hi ps*(total num ps)^3 := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have h := root_certificate (hi p) (lo p) (by rw [local_id]; omega)
    change (lo p*total lo ps)*(den p*total den ps)^3≤(hi p*total hi ps)*(num p*total num ps)^3
    simpa only [Nat.mul_pow,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm,den,num] using Nat.mul_le_mul h ih

private theorem cop_prod (p : Panel) (ps : List Panel)
    (cs : ∀t∈ps,Nat.Coprime (modulus p.r) (modulus t.r)) : Nat.Coprime (modulus p.r) (periods ps) := by
  induction ps with
  | nil => exact Nat.coprime_one_right _
  | cons t ts ih => exact (cs t (.head _)).mul_right (ih (fun u hu => cs u (.tail _ hu)))

theorem actual_period (ps : List Panel) (co : independent ps) : period (ps.map Panel.r)=periods ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨all,tail⟩ := List.pairwise_cons.mp co
    change Nat.lcm (modulus p.r) (period (ps.map Panel.r))=(modulus p.r)*periods ps
    rw [ih tail,Nat.lcm_eq_mul_div,(cop_prod p ps all).gcd_eq_one,Nat.div_one]

private theorem ratios (ps : List Panel) : total lo ps=cost (ps.map Panel.r) ∧
    total hi ps=periods ps*factors (axes (ps.map Panel.r)) := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    obtain ⟨one,two⟩ := ih
    constructor
    · change lo p*total lo ps=(p.r.toPalette.axis.support*supports (axes (ps.map Panel.r)))^2*
          ((p.r.a+p.r.b)*nonzeroBins (axes (ps.map Panel.r)))
      rw [one]
      simp only [lo,cost,Nat.mul_pow,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
    · change hi p*total hi ps=(modulus p.r*periods ps)*(p.r.toPalette.axis.factor*factors (axes (ps.map Panel.r)))
      rw [two]
      simp only [hi,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

private theorem positive (ps : List Panel) (good : ∀p∈ps,0<p.r.a+p.r.b) : 0<total hi ps := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have h := good p (.head _)
    apply Nat.mul_pos _ (ih (fun z hz => good z (.tail _ hz)))
    change 0<(p.r.a+p.r.b+1)*((p.r.a+1)*p.r.a+p.r.b)
    apply Nat.mul_pos (Nat.zero_lt_succ _)
    rw [Nat.succ_mul]
    omega

/-- At every selected intersection, the actual modular B3 counting theorem
implies the product of the one-coordinate rational passing fractions. -/
theorem linear_subrow (ps : List Panel) (co : independent ps) (good : ∀p∈ps,0<p.r.a+p.r.b)
    (sites : List Nat) (nd : sites.Nodup) (unique : ListTripleBridge.Unique (fun x => x∈sites))
    (std : ∀p∈ps,∀x∈sites,Standard p.r x) (origin R U : Nat)
    (diam : ∀x∈sites,origin≤x ∧ x≤origin+R)
    (up : 8*R+6*periods ps+4*sites.length^2*periods ps≤U^3) :
    sites.length*total den ps≤U*total num ps := by
  have eq := ratios ps
  have exactP := actual_period ps co
  have h := subrow (ps.map Panel.r) sites nd unique (fun r hr x hx => by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    exact std p hp x hx) origin R diam
  rw [exactP,←eq.2,←eq.1] at h
  exact linear _ _ _ _ _ _ (positive ps good) (Nat.le_trans h (Nat.mul_le_mul_right _ up)) (cert ps)

end Erdos41.PaletteFailureFaces
#print axioms Erdos41.PaletteFailureFaces.actual_period
#print axioms Erdos41.PaletteFailureFaces.cert
#print axioms Erdos41.PaletteFailureFaces.linear_subrow
