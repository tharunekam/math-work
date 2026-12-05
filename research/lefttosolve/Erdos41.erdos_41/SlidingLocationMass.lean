module
prelude
public import SlidingLocationSpectrum

@[expose] public section
namespace Erdos41.SlidingLocationMass
open CrossingHorizon CrossingBoxes WideDyadicHarmonic SlidingRankList SlidingSitePiece
open CubicDeletionBox (pick pick_mem pick_nodup)

private theorem residue_gap (m b c : Nat) (same : b%m=c%m) (lt : b<c) : b+m≤c := by
  have a := Nat.mod_add_div b m
  have z := Nat.mod_add_div c m
  have le : b/m<c/m := by
    apply Classical.byContradiction
    intro wrong
    have charge := Nat.mul_le_mul_left m (show c/m≤b/m by omega)
    omega
  have pay := Nat.mul_le_mul_left m le
  rw [Nat.mul_succ] at pay
  omega

/-- Across every finite set of distinct poor (length, start) pairs,
the sum of the reciprocals of the window lengths has a uniform absolute
upper bound. All windows may overlap. Powers of two clear denominators. -/
theorem mass (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    {d : Nat} (dp : 0<d) (cap : ∀i,f i≤(d*(i+1))^3) (K J p : Nat) (late : 8192*(d*(p+1))<J)
    (ss : List Pair) (nd : ss.Nodup) (where_ : ∀s∈ss,J≤s.1 ∧ s.1≤2*J)
    (few : ∀s∈ss,(ranks f K (2^s.1) s.2).length≤p) :
    measure ss (fun s => 2^(2*J-s.1))≤2^(2*J)*(2097152*d*(p+1)*(K+1)) := by
  let U := 2^(2*J)
  let C := 2097152*d*(p+1)*(K+1)
  let m := fun s : Pair => 2^s.1
  let w := fun s : Pair => 2^(2*J-s.1)
  let ys := fun z => pick (fun s : Pair => s.2%m s=z%m s) ss
  have per (z : Nat) : (ys z).length≤C := by
    apply SlidingLocationSpectrum.bound f inc valid dp cap K J p late _ (pick_nodup _ nd)
    · intro s hs u hu ne same
      have neq : s.2≠u.2 := fun eq => ne (Prod.ext same eq)
      have a := (pick_mem.mp hs).2
      have b := (pick_mem.mp hu).2
      dsimp only [m] at a b
      rw [←same] at b
      have eq := a.trans b.symm
      rw [←same]
      by_cases ord : s.2<u.2
      · exact Or.inl (residue_gap _ _ _ eq ord)
      · exact Or.inr (residue_gap _ _ _ eq.symm (by omega))
    · intro s hs; exact where_ s (pick_mem.mp hs).1
    · intro s hs; exact few s (pick_mem.mp hs).1
  let src := family ss (fun s => List.range (w s))
  let dst := family (List.range U) ys
  let color := fun (s : Pair) (i : Nat) => s.2%m s+m s*i
  let code := fun a : Pair×Nat => (color a.1 a.2,a.1)
  have covers (a : Pair×Nat) (ha : a∈src) : code a∈dst := by
    obtain ⟨s,i⟩ := a
    obtain ⟨hs,hi⟩ := mem_family.mp ha
    have mp : 0<m s := Nat.pow_pos (by decide)
    have rem := Nat.mod_lt s.2 mp
    have vol : m s*w s=U := by
      dsimp only [m,w,U]; rw [←Nat.pow_add,show s.1+(2*J-s.1)=2*J by have h := (where_ s hs).2; omega]
    have paid := Nat.mul_le_mul_left (m s) (List.mem_range.mp hi)
    rw [Nat.mul_succ,vol] at paid
    have inside : color s i<U := by dsimp only [color]; omega
    apply mem_family.mpr
    refine ⟨List.mem_range.mpr inside,pick_mem.mpr ⟨hs,?_⟩⟩
    dsimp only [color]
    rw [Nat.add_mul_mod_self_left,Nat.mod_mod]
  have one (a b : Pair×Nat) (_ : a∈src) (_ : b∈src) (eq : code a=code b) : a=b := by
    obtain ⟨s,i⟩ := a; obtain ⟨u,j⟩ := b
    have label := congrArg (fun z : Nat×Pair => z.2) eq
    change s=u at label; subst u
    have raw := congrArg (fun z : Nat×Pair => z.1) eq
    change s.2%m s+m s*i=s.2%m s+m s*j at raw
    have value : m s*i=m s*j := by omega
    have mp : 0<m s := Nat.pow_pos (by decide)
    have le := Nat.le_of_mul_le_mul_left (Nat.le_of_eq value) mp
    have ge := Nat.le_of_mul_le_mul_left (Nat.le_of_eq value.symm) mp
    exact Prod.ext rfl (by omega)
  have inject := CubicDeletionCode.injection src dst code (distinct_family nd (fun _ _ => List.nodup_range)) covers one
  have left : src.length=measure ss w := by
    rw [family_measure]; exact measure_congr _ _ _ (fun _ _ => List.length_range)
  have right : dst.length≤U*C := by
    rw [family_measure]
    simpa only [List.length_range] using CubicGapCharge.measure_cap (List.range U) (fun z => (ys z).length) C (fun z _ => per z)
  rw [left] at inject
  exact Nat.le_trans inject right

end Erdos41.SlidingLocationMass
#print axioms Erdos41.SlidingLocationMass.mass
