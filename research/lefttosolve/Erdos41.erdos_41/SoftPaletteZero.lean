module
prelude
public import HereditaryFailureMoment

@[expose] public section
namespace Erdos41.SoftPaletteZero
open PaletteFailureFaces PaletteFailureMoment PaletteProductTest

def siteWeight (ps : List Panel) (x : Nat) := weight ((ps.map test).map Test.toAxis) x

def ExcludesCritical (P : Nat → Prop) : Prop := ∀D : Nat,∃ps : List Panel,∃W : Nat,
    independent ps ∧ (∀p∈ps,0<p.r.a+p.r.b) ∧ (∀x,P x → W≤siteWeight ps x) ∧
    (8*D+10)*budget (ps.map test)<denoms (ps.map test)*W

private theorem sites_sum (xs : List Nat) (f : Nat → Nat) (W : Nat) (above : ∀x∈xs,W≤f x) :
    xs.length*W≤(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := ih (fun y hy => above y (.tail _ hy))
    have one := above x (.head _)
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul]
    omega

/-- A sitewise test with a possibly different set of defective prime
residues at every site excludes a cubic physical row at this price. -/
theorem rejects (ps : List Panel) (D W : Nat) (co : independent ps) (good : ∀p∈ps,0<p.r.a+p.r.b)
    (strict : (8*D+10)*budget (ps.map test)<denoms (ps.map test)*W)
    (sites : List Nat) (nd : sites.Nodup) (unique : ListTripleBridge.Unique (fun x => x∈sites))
    (eligible : ∀x∈sites,W≤siteWeight ps x) (origin R : Nat)
    (diam : ∀x∈sites,origin≤x ∧ x≤origin+R) (pos : 0<sites.length) (rich : periods ps≤sites.length) :
    D*sites.length^3<R := by
  rcases Decidable.em (D*sites.length^3<R) with done|bad
  · exact done
  · let m := sites.length
    let K := 8*D+10
    have one : 1≤m := pos
    have rsmall : R≤D*m^3 := Nat.le_of_not_gt bad
    have a : m≤m^3 := by
      have two := Nat.mul_le_mul_right m one
      simp only [Nat.one_mul] at two
      have three := Nat.mul_le_mul_right m two
      simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using Nat.le_trans two three
    have kpos : 1≤K := by dsimp [K]; omega
    have k3 : K≤K^3 := by
      have two := Nat.mul_le_mul_right K kpos
      simp only [Nat.one_mul] at two
      have three := Nat.mul_le_mul_right K two
      simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using Nat.le_trans two three
    have upper : 8*R+6*periods ps+4*m^2*periods ps≤(K*m)^3 := by
      calc
        _ ≤ 8*(D*m^3)+6*m^3+4*m^2*m := Nat.add_le_add
          (Nat.add_le_add (Nat.mul_le_mul_left 8 rsmall) (Nat.mul_le_mul_left 6 (Nat.le_trans rich a)))
          (Nat.mul_le_mul_left (4*m^2) rich)
        _ = K*m^3 := by dsimp [K]; grind
        _ ≤ K^3*m^3 := Nat.mul_le_mul_right _ k3
        _ = (K*m)^3 := (Nat.mul_pow _ _ _).symm
    have h := HereditaryFailureMoment.product ps co good sites nd unique origin R (K*m) diam upper
    have small := sites_sum sites (siteWeight ps) W eligible
    have scaled := Nat.le_trans (Nat.mul_le_mul_left (denoms (ps.map test)) small) h
    have exactS : (denoms (ps.map test)*W)*m≤(K*budget (ps.map test))*m := by
      simpa only [m,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using scaled
    exact False.elim (Nat.not_lt_of_ge (Nat.le_of_mul_le_mul_right exactS pos) strict)

/-- All cubic counting prices vanish under repeated large individual-site
residue-moment tests, including hosts with site-dependent exceptional primes. -/
theorem eventually_below (P : Nat → Prop) (unique : ListTripleBridge.Unique P)
    (sieve : ExcludesCritical P) (D : Nat) :
    ∃b : Nat,∀N,b≤N → ∀sites : List Nat, sites.Nodup → (∀x∈sites,P x ∧ x≤N) → D*sites.length^3<N := by
  obtain ⟨ps,W,co,good,marked,strict⟩ := sieve D
  refine ⟨D*(periods ps+1)^3+1,?_⟩
  intro N late sites nd valid
  rcases Decidable.em (periods ps+1≤sites.length) with enough|small
  · have u : ListTripleBridge.Unique (fun x => x∈sites) := by
      intro a b ha hb
      exact unique a b (fun x h => (valid x (ha x h)).1) (fun x h => (valid x (hb x h)).1)
    exact rejects ps D W co good strict sites nd u (fun x h => marked x (valid x h).1)
      0 N (fun x h => ⟨Nat.zero_le _,by simpa only [Nat.zero_add] using (valid x h).2⟩) (by omega) (by omega)
  · have sz : sites.length≤periods ps+1 := by omega
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left D (Nat.pow_le_pow_left sz 3)) (by omega)

end Erdos41.SoftPaletteZero
#print axioms Erdos41.SoftPaletteZero.rejects
#print axioms Erdos41.SoftPaletteZero.eventually_below
