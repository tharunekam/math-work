module
prelude
public import HereditaryPaletteEnergy
public import Init.Data.Int.DivMod.Lemmas
public import Init.Data.Nat.Lcm

@[expose] public section
namespace Erdos41.PalettePeriods
open HereditaryPaletteEnergy PaletteTableIndex

def modulus (r : Residues Nat) := r.a+r.b+1

def period : List (Residues Nat) → Nat
  | [] => 1
  | r::rs => Nat.lcm (modulus r) (period rs)

def Standard (r : Residues Nat) (x : Nat) : Prop :=
  (modulus r : Int) ∣ (x:Int)-(r.residue x).val

def raw (p : Nat×Nat) : Int := (p.1:Int)-p.2

theorem residue (r : Residues Nat) (p : Nat×Nat) (hx : Standard r p.1)
    (hy : Standard r p.2) :
    (modulus r : Int) ∣ raw p-(r.digit p:Int) := by
  have left := Int.dvd_sub hx hy
  have right : (modulus r : Int) ∣
      ((r.residue p.1).val:Int)-(r.residue p.2).val-(r.digit p:Int) := by
    have a := (r.residue p.1).isLt
    have b := (r.residue p.2).isLt
    dsimp only [Residues.digit]
    split
    next le =>
      refine ⟨0, ?_⟩
      simp only [Int.mul_zero]
      omega
    next nle =>
      refine ⟨-1, ?_⟩
      simp only [Int.mul_neg,Int.mul_one,modulus,Int.natCast_add,Int.natCast_one]
      omega
  have both := Int.dvd_add left right
  apply Int.dvd_trans (Int.dvd_refl _) ?_
  have eq : ((p.1:Int)-(r.residue p.1).val-((p.2:Int)-(r.residue p.2).val))+
      ((r.residue p.1).val-(r.residue p.2).val-(r.digit p:Int)) = raw p-(r.digit p:Int) := by
    unfold raw
    omega
  rw [eq] at both
  exact both

private theorem split_digits {a b u v t : Nat} (x : u<t) (y : v<t)
    (eq : a*t+u=b*t+v) : a=b ∧ u=v := by
  have one : ¬a<b := by
    intro ab
    have h := Nat.mul_le_mul_right t (Nat.succ_le_of_lt ab)
    rw [Nat.succ_mul] at h
    omega
  have two : ¬b<a := by
    intro ba
    have h := Nat.mul_le_mul_right t (Nat.succ_le_of_lt ba)
    rw [Nat.succ_mul] at h
    omega
  have same : a=b := by omega
  rw [same] at eq
  exact ⟨same,by omega⟩

theorem period_dvd (rs : List (Residues Nat)) (p q : Nat×Nat)
    (std : ∀r∈rs,Standard r p.1 ∧ Standard r p.2 ∧ Standard r q.1 ∧ Standard r q.2)
    (eq : bin rs p=bin rs q) : (period rs : Int) ∣ raw p-raw q := by
  induction rs with
  | nil => exact Int.one_dvd _
  | cons r rs ih =>
    have parts := split_digits (bin_lt rs p) (bin_lt rs q) eq
    have all := std r (.head _)
    have a := residue r p all.1 all.2.1
    have b := residue r q all.2.2.1 all.2.2.2
    rw [parts.1] at a
    have prim := Int.dvd_sub a b
    have sub : raw p-(r.digit q:Int)-(raw q-(r.digit q:Int))=raw p-raw q := by omega
    rw [sub] at prim
    have tail := ih (fun t ht => std t (.tail _ ht)) parts.2
    rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at prim tail ⊢
    exact Nat.lcm_dvd prim tail

end Erdos41.PalettePeriods
#print axioms Erdos41.PalettePeriods.residue
#print axioms Erdos41.PalettePeriods.period_dvd
