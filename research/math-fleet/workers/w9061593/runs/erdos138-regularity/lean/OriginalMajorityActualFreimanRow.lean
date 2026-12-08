import OriginalMajorityDiameter
import DenseQuadExtension

namespace E138Regularity.Higher.Majority

/-- A majority integer row inside a genuine physical progression has a
single exact affine output on ALL its marks. The input is mathlib's original
sixth-Freiman predicate and the target only needs an additive group. -/
theorem actual_majority_progression_affine {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {m : ℕ} (pos : 0<m) (R : Finset ℕ) (zero : 0∈R) (top : m∈R)
    (cap : ∀ a∈R, a≤m) (large : m<2*(R.card-1))
    (S : Set G) (base step : G) (f : G→H)
    (sites : ∀ i∈R, base+i•step∈S) (law : IsAddFreimanHom 6 S Set.univ f) :
    ∃ slope : H, ∀ i∈R, f (base+i•step)=f base+i•slope := by
  classical
  let φ := localQuadValue S f
  have mark (i : ℕ) (hi : i∈R) : S := ⟨base+i•step,sites i hi⟩
  have covered (t : ℕ) (ht : t≤m) : ∃ w : FiberQuad S, w.input=t•step := by
    obtain ⟨a,ha,b,hb,c,hc,d,hd,eq⟩ := majority_diameter_four_difference pos R zero top cap large t ht
    let W : FiberQuad S := ⟨mark a ha,mark b hb,mark c hc,mark d hd⟩
    have lifted : t•step+c•step+d•step=a•step+b•step := by
      simpa only [add_nsmul] using congrArg (fun n : ℕ => n•step) eq
    refine ⟨W,?_⟩
    calc
      W.input = (a•step+b•step)-(c•step+d•step) := by dsimp [W,mark,FiberQuad.input]; abel
      _ = t•step := by rw [←lifted]; abel
  have baseSite : base∈S := by simpa using sites 0 zero
  let o : S := ⟨base,baseSite⟩
  let empty : FiberQuad S := ⟨o,o,o,o⟩
  have input₀ : empty.input=0 := by dsimp [empty,FiberQuad.input]; abel
  have output₀ : empty.output f=0 := by dsimp [empty,FiberQuad.output]; abel
  have φ₀ : φ 0=0 := by
    change localQuadValue S f 0=0
    rw [←input₀,localQuadValue_spec law empty,output₀]
  have stepPresent : ∃ w : FiberQuad S, w.input=step := by
    simpa only [one_nsmul] using covered 1 pos
  have atIndex (i : ℕ) (hi : i≤m) : φ (i•step)=i•φ step := by
    induction i with
    | zero => simpa only [zero_nsmul] using φ₀
    | succ i ih =>
      have prior : i≤m := by omega
      have next : ∃ w : FiberQuad S, w.input=i•step+step := by
        simpa only [succ_nsmul] using covered (i+1) hi
      rw [succ_nsmul,succ_nsmul]
      exact (quad_value_partial_additive law (i•step) step (covered i prior) stepPresent next).trans
        (congrArg (fun z : H => z+φ step) (ih prior))
  refine ⟨φ step,?_⟩
  intro i hi
  let W : FiberQuad S := ⟨mark i hi,o,o,o⟩
  have inW : W.input=i•step := by dsimp [W,mark,o,FiberQuad.input]; abel
  have outW : W.output f=f (base+i•step)-f base := by dsimp [W,mark,o,FiberQuad.output]; abel
  have value := localQuadValue_spec law W
  rw [inW,outW] at value
  change φ (i•step)=_ at value
  have result := value.symm.trans (atIndex i (cap i hi))
  calc
    f (base+i•step) = f base+(f (base+i•step)-f base) := by abel
    _ = f base+i•φ step := by rw [result]

end E138Regularity.Higher.Majority
