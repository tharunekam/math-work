import FieldGramBindingReal

namespace Erdos132.FieldReparam.Gram
open Erdos132.FourCoefficient (Closed equation)
open Erdos132.FieldSpoke (Model)
open Erdos132.FieldSpoke.PlaneFrame (Realizes)
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (assign colour)
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
open Erdos132.FieldQuota (digit)
open Erdos132.FieldQuota.PairIndices (offset)
local notation "valAt" => Erdos132.ReflectedSparse.eval

theorem physical_choice {s : System} {weights : List Int} {choices : List Primitive}
    {n : Nat} [NeZero n] [NeZero s.palette] (pal : s.palette≤8)
    (checked : s.checkedAt n=true) (bound : spectrumOK s weights choices=true)
    (p : Fin n → Plane) (q : Fin s.palette → ℝ)
    (distinct : Function.Injective q) (positive : ∀ c, 0<q c)
    (measure : ∀ i j, i<j → sqDist (p i) (p j)=q (colour (k:=s.palette) s.word i j)) :
    ∃ h∈choices, valAt (assign q) (seed weights h)=0 :=
  choose_branch bound (assign q)
    (ReflectedSpectrum.System.realizationAt (s:=s) pal checked p q distinct (fun c => (positive c).ne') measure)

private theorem colour_value {n k : Nat} [NeZero k] (w : Nat) {i j : Fin n}
    (ij : i<j) : (colour (k:=k) w i j).val=digit w (offset n (i.val,j.val))%k := by
  have lt : i.val<j.val := ij
  simp only [colour,Fin.val_ofNat,ReflectedPattern.digit,min_eq_left lt.le,max_eq_right lt.le,
    Nat.shiftRight_eq_div_pow,Nat.pow_mul,offset,digit] <;> rfl

/-- A checked sparse coordinate system applied to the actual finite point set
produces the normalized real root, positive physical scale and all ordered
core measurements from the single primitive branch chosen by the spectrum. -/
theorem physical_branch {s : System} {prior : Poly} {weights : List Int}
    {h : Primitive} {r : Change} {m : Model} [NeZero m.n] [NeZero s.palette]
    (bound : coordinatesOK s prior weights h r m=true) (checked : s.checkedFrom m.n [prior]=true)
    (raw : h.check r=true) (changed : r.check=true) (matched : «matches» r m=true)
    (closed : ∀ v∈m.palette, Closed m.m v) (indexed : FieldQuota.PairIndices.paletteOK m=true)
    (four : m.palette.length=4) (x : Nat → Plane) (q : Fin s.palette → ℝ)
    (distinct : Function.Injective q) (positive : ∀ c, 0<q c)
    (measure : ∀ i j : Fin m.n, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=s.palette) s.word i j))
    (branch : valAt (assign q) (seed weights h)=0) :
    ∃ scale t : ℝ, 0<scale ∧ equation m.m t=0 ∧ Realizes m scale t x ∧
      ∀ k : Fin s.palette, q k=scale*FourCoefficient.eval (m.palette.getD k.val FieldSpoke.zero) t := by
  have initial := seed_from_branch bound (assign q) branch
  obtain ⟨palette,word,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp bound).1).1
  have cap : s.palette≤8 := by omega
  let X := assign q
  let Q := fun k => valAt X (variableAt k)
  let Z := valAt X (linear 0 weights)
  have actual (k : Fin s.palette) : Q k.val=q k := ReflectedSpectrum.key_value cap q k
  have pos : 0<Q 0 := (actual ⟨0,by omega⟩).symm ▸ positive ⟨0,by omega⟩
  have zeros := ReflectedSpectrum.System.realizationFrom (s:=s) cap checked (fun i => x i.val) q initial distinct (fun c => (positive c).ne') measure
  have ge := coordinate_equations bound X zeros
  have fac : homogeneous Z (Q 0) (h.factor.length-1) h.factor=0 := by
    simpa only [seed,eval_hom,X,Q,Z] using branch
  obtain ⟨_,order,bounds⟩ := FieldQuota.PairIndices.colour_bounds indexed
  have lengths (i j : Nat) (ij : i<j) (jn : j<m.n) :
      sqDist (x i) (x j)=Q (digit m.word (offset m.n (i,j))) := by
    let a : Fin m.n := ⟨i,by omega⟩
    let b : Fin m.n := ⟨j,jn⟩
    have ab : a<b := ij
    have ins : offset m.n (i,j)<m.n*(m.n-1)/2 := by
      apply List.mem_range.mp
      rw [←(of_decide_eq_true order :
        (FieldQuota.PairIndices.pairs m.n).map (offset m.n)=List.range (m.n*(m.n-1)/2))]
      exact List.mem_map.mpr ⟨(i,j),FieldQuota.PairIndices.mem_pairs.mpr ⟨ij,jn⟩,rfl⟩
    have small := bounds _ ins
    have colourEq := colour_value (k:=s.palette) s.word ab
    rw [word,Nat.mod_eq_of_lt (show digit m.word (offset m.n (a.val,b.val))<s.palette by simpa only [palette] using small)] at colourEq
    exact (measure a b ab).trans ((actual _).symm.trans (congrArg Q colourEq))
  obtain ⟨sp,rt,re⟩ := realizes_from_homogeneous_core raw changed matched closed indexed four x Q Z pos
    (rawPower h) (fun k hk => (ge k hk).1) lengths fac (fun k hk => (ge k hk).2)
  have root := dehomogenize_factor Z (Q 0) pos.ne' (by omega) fac
  obtain ⟨vp,_,list⟩ := normalize_primitive_root raw changed matched closed root
  have coord (k : Nat) (hk : k<4) := dehomogenize_coordinate pos.ne' (ge k hk).1 (ge k hk).2
  obtain ⟨_,scales⟩ := physical_palette pos raw vp list coord
  exact ⟨_,_,sp,rt,re,fun k => (actual k).symm.trans (scales k.val (by simpa only [←palette] using k.isLt))⟩

end Erdos132.FieldReparam.Gram
#print axioms Erdos132.FieldReparam.Gram.physical_choice
#print axioms Erdos132.FieldReparam.Gram.physical_branch
