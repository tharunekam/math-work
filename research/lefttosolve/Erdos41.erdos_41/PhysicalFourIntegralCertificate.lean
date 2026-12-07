module
prelude
public import MixedFourLinearCertificate
@[expose] public section

namespace Erdos41.PhysicalFourIntegralCertificate
open MixedFourLinearCertificate

def basis : Nat → Nat → Row
  | 0, _ => []
  | n+1, 0 => 1 :: List.replicate n 0
  | n+1, i+1 => 0 :: basis n i

private theorem zeros (f : Nat → Int) (s n : Nat) :
    evaluate f s (List.replicate n (0:Int))=0 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,evaluate,ih]

private theorem unit_value (f : Nat → Int) (s n i : Nat) (hi : i<n) :
    evaluate f s (basis n i)=f (s+i) := by
  induction n generalizing s i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [basis,evaluate,zeros]
    | succ i =>
      simp only [basis,evaluate,Int.zero_mul,Int.zero_add,ih (s+1) i (by omega)]
      congr 1
      omega


def valueAt (sites : List Nat) (i : Nat) : Int := (sites[i]?.getD 0 : Nat)

def physical (sites : List Nat) (r : Row) : Bool :=
  r.length==sites.length && (r.map Int.toNat).sum==4 &&
  (r.map (fun x => (-x).toNat)).sum==4 && evaluate (valueAt sites) 0 r==0

def Law (sites : List Nat) (f : Nat → Int) : Prop :=
  ∀ r, physical sites r=true → evaluate f 0 r=0

def target (sites : List Nat) (u : Row) (i : Nat) : Row :=
  plus (basis sites.length i) (plus (scale (-1) (basis sites.length 0))
    (scale (-valueAt sites i) u))

def checked (sites : List Nat) (u : Row) (rows weights : List Row) : Bool :=
  rows.all (physical sites) && (List.range sites.length).all (fun i =>
    combine (weights[i]?.getD []) rows==target sites u i)

theorem integral_row (sites : List Nat) (u : Row) (rows weights : List Row)
    (hc : checked sites u rows weights=true) (i : Nat) (hi : i<sites.length) :
    combine (weights[i]?.getD []) rows=target sites u i := by
  obtain ⟨_,h⟩ := Bool.and_eq_true_iff.mp hc
  exact beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))

theorem affine (sites : List Nat) (u : Row) (rows weights : List Row)
    (hc : checked sites u rows weights=true) (f : Nat → Int) (hf : Law sites f)
    (i : Nat) (hi : i<sites.length) :
    f i=f 0+valueAt sites i*evaluate f 0 u := by
  have pv := (Bool.and_eq_true_iff.mp hc).1
  have zero := kills_combination f 0 (weights[i]?.getD []) rows
    (fun r hr => hf r (List.all_eq_true.mp pv r hr))
  rw [integral_row sites u rows weights hc i hi] at zero
  have hp : 0<sites.length := by omega
  simp only [target,evaluate_plus,evaluate_scale,unit_value f 0 sites.length i hi,
    unit_value f 0 sites.length 0 hp,Nat.zero_add,Int.neg_mul,Int.one_mul] at zero
  omega

end Erdos41.PhysicalFourIntegralCertificate
#print axioms Erdos41.PhysicalFourIntegralCertificate.integral_row
#print axioms Erdos41.PhysicalFourIntegralCertificate.affine
