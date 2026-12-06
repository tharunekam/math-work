import MathFleet.W406.Repaired43.PositiveReflection
import MathFleet.W114.Repaired43.Branch61Compact

/-! Complete finite assembly of the 43-case once the 47 subtree is supplied. -/
namespace MathFleet.W406.Repaired43.ReflectedOuter

open MathFleet.W114 MathFleet.W114.Repaired43.PositiveCheck

private abbrev Fits (l : ℕ) (s : Child) : Prop :=
  Derives l s.1 s.2.1 s.2.2.1 s.2.2.2.toFinset

private inductive Ready (l : ℕ) : List Child → Prop
  | nil : Ready l []
  | cons {s ss} : Fits l s → Ready l ss → Ready l (s::ss)

private theorem Ready.atMember {l : ℕ} {cs : List Child} (ready : Ready l cs) :
    ∀ s ∈ cs, Fits l s := by
  induction ready with
  | nil => simp
  | cons hv _ ih =>
    intro s hs
    rcases List.mem_cons.mp hs with rfl | h
    · exact hv
    · exact ih s h

private theorem finish {l : ℕ} (s : Child) (p : MathFleet.W406.PositiveNat.Prices)
    (cs : List Child)
    (ok : MathFleet.W406.PositiveNat.check MathFleet.W114.Repaired43.ZeroThree.compositeTest s.1 s.2.1 s.2.2.1 s.2.2.2 p = true ∧
          MathFleet.W406.PositiveNat.children MathFleet.W114.Repaired43.ZeroThree.compositeTest s.1 s.2.1 s.2.2.1 s.2.2.2 p.cutoff = cs)
    (ready : Ready l cs) : Fits (l+1) s := by
  apply MathFleet.W406.Repaired43.PositiveReflection.derive ok.1
  rw [ok.2]
  exact ready.atMember

private def s0 : Child := (257,0,35184372088832,[61,103,127,151,191,257])
private def s1 : Child := (383,0,2251799813685248,[43,61,103,127,151,191,383])
private def s2 : Child := (191,1,17592186044416,[43,61,103,127,151,191])
private def s3 : Child := (191,0,4398046511104,[43,61,103,113,127,191])
private def s4 : Child := (257,1,549755813888,[61,103,127,151,257])
private def s5 : Child := (383,1,35184372088832,[43,61,103,127,151,383])
private def s6 : Child := (127,1,68719476736,[43,61,103,113,127])
private def s7 : Child := (151,0,1099511627776,[31,43,71,103,127,151])
private def s8 : Child := (151,2,274877906944,[43,61,103,127,151])
private def s9 : Child := (191,1,2199023255552,[13,43,61,127,151,191])
private def s10 : Child := (191,1,137438953472,[43,61,103,151,191])
private def s11 : Child := (191,1,2199023255552,[19,43,61,103,127,191])
private def s12 : Child := (113,1,536870912,[43,61,103,113])
private def s13 : Child := (127,0,137438953472,[19,31,43,71,103,127])
private def s14 : Child := (127,1,8589934592,[13,43,61,113,127])
private def s15 : Child := (127,2,34359738368,[19,43,61,103,127])
private def s16 : Child := (151,2,137438953472,[31,43,103,127,151])
private def s17 : Child := (151,2,34359738368,[13,43,61,127,151])
private def s18 : Child := (151,2,2147483648,[43,61,103,151])
private def s19 : Child := (71,0,268435456,[13,19,43,61,71])
private def s20 : Child := (103,0,1073741824,[19,31,43,71,103])
private def s21 : Child := (103,2,268435456,[19,43,61,103])
private def s22 : Child := (113,1,268435456,[31,43,103,113])
private def s23 : Child := (113,1,67108864,[13,43,61,113])
private def s24 : Child := (127,0,17179869184,[13,19,31,43,71,127])
private def s25 : Child := (127,2,17179869184,[19,31,43,103,127])
private def s26 : Child := (127,2,4294967296,[13,19,43,61,127])
private def s27 : Child := (47,1,268435456,[13,19,31,43,47])
private def s28 : Child := (61,2,33554432,[13,19,43,61])
private def s29 : Child := (71,0,134217728,[13,19,31,43,71])
private def s30 : Child := (103,2,134217728,[19,31,43,103])
private def s31 : Child := (113,1,33554432,[13,31,43,113])
private def s32 : Child := (127,2,2147483648,[13,19,31,43,127])
private def s33 : Child := (43,2,16777216,[13,19,31,43])
private theorem v0 : Fits 40 s0 := by
  have heq : ([61,103,127,151,191,257] : List ℕ).toFinset = ({61,103,127,151,191,257} : Finset ℕ) := by decide
  change Derives 40 257 0 35184372088832 ([61,103,127,151,191,257] : List ℕ).toFinset
  rw [heq]
  exact MathFleet.W114.Repaired43.ZeroThree.Branch61Compact.closed_40_257_0_35184372088832_61_103_127_151_191_257

private theorem v1 : Fits 40 s1 := by
  have heq : ([43,61,103,127,151,191,383] : List ℕ).toFinset = ({43,61,103,127,151,191,383} : Finset ℕ) := by decide
  change Derives 40 383 0 2251799813685248 ([43,61,103,127,151,191,383] : List ℕ).toFinset
  rw [heq]
  exact MathFleet.W114.Repaired43.ZeroThree.Branch61Compact.closed_40_383_0_2251799813685248_43_61_103_127_151_191_383

set_option maxRecDepth 32768 in
private theorem v2 : Fits 41 s2 :=
  finish s2 ⟨384,82834,13,1073741824,2799711,[390310,4418691,2612511,25926,444614,25926]⟩ [s0,s1] (by decide +kernel) (.cons v0 (.cons v1 .nil))

private theorem v3 : Fits 41 s3 := by
  have heq : ([43,61,103,113,127,191] : List ℕ).toFinset = ({43,61,103,113,127,191} : Finset ℕ) := by decide
  change Derives 41 191 0 4398046511104 ([43,61,103,113,127,191] : List ℕ).toFinset
  rw [heq]
  exact MathFleet.W114.Repaired43.ZeroThree.Branch61Compact.closed_41_191_0_4398046511104_43_61_103_113_127_191

set_option maxRecDepth 32768 in
private theorem v4 : Fits 41 s4 :=
  finish s4 ⟨258,65483,13,1073741824,5621685,[4418691,2612511,32796,444614,522503]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v5 : Fits 41 s5 :=
  finish s5 ⟨384,68538,13,1073741824,2794303,[390310,4418691,2612511,31334,444614,1403585]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v6 : Fits 42 s6 :=
  finish s6 ⟨192,58439,13,1073741824,7998298,[390310,4418691,2612511,74241,36749]⟩ [s3] (by decide +kernel) (.cons v3 .nil)

set_option maxRecDepth 32768 in
private theorem v7 : Fits 42 s7 :=
  finish s7 ⟨152,1216,13,16777216,27617,[33894,27617,118988,40821,27617,27617]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v8 : Fits 42 s8 :=
  finish s8 ⟨384,58495,13,536870912,847313,[195155,2209346,1306256,565506,222307]⟩ [s2,s4,s5] (by decide +kernel) (.cons v2 (.cons v4 (.cons v5 .nil)))

set_option maxRecDepth 32768 in
private theorem v9 : Fits 42 s9 :=
  finish s9 ⟨192,46847,13,536870912,3878224,[646055,316080,2209346,22921,222307,22921]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v10 : Fits 42 s10 :=
  finish s10 ⟨192,44626,13,536870912,3999149,[195155,2209346,1306256,222307,24062]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v11 : Fits 42 s11 :=
  finish s11 ⟨192,54296,13,536870912,3999149,[1771852,195155,2209346,1306256,19777,19777]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v12 : Fits 43 s12 :=
  finish s12 ⟨128,33355,13,536870912,5651273,[195155,2209346,1306256,37121]⟩ [s6] (by decide +kernel) (.cons v6 .nil)

set_option maxRecDepth 32768 in
private theorem v13 : Fits 43 s13 :=
  finish s13 ⟨152,608,13,16777216,55280,[55371,55280,55280,118988,55280,55280]⟩ [s7] (by decide +kernel) (.cons v7 .nil)

set_option maxRecDepth 32768 in
private theorem v14 : Fits 43 s14 :=
  finish s14 ⟨128,36129,13,536870912,5651273,[766980,195155,2209346,37121,29721]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v15 : Fits 43 s15 :=
  finish s15 ⟨192,42721,13,536870912,2979219,[1771852,1215085,2209346,1306256,25135]⟩ [s8,s11] (by decide +kernel) (.cons v8 (.cons v11 .nil))

set_option maxRecDepth 32768 in
private theorem v16 : Fits 43 s16 :=
  finish s16 ⟨152,1216,13,16777216,176603,[33894,27617,40821,27617,27617]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v17 : Fits 43 s17 :=
  finish s17 ⟨192,37992,13,536870912,2817629,[646055,1376675,2209346,28264,222307]⟩ [s9] (by decide +kernel) (.cons v9 .nil)

set_option maxRecDepth 32768 in
private theorem v18 : Fits 43 s18 :=
  finish s18 ⟨192,35582,13,536870912,2810843,[1383461,2209346,1306256,222307]⟩ [s10] (by decide +kernel) (.cons v10 .nil)

private theorem v19 : Fits 44 s19 := by
  have heq : ([13,19,43,61,71] : List ℕ).toFinset = ({13,19,43,61,71} : Finset ℕ) := by decide
  change Derives 44 71 0 268435456 ([13,19,43,61,71] : List ℕ).toFinset
  rw [heq]
  exact MathFleet.W114.Repaired43.ZeroThree.Branch61Compact.closed_44_71_0_268435456_13_19_43_61_71

set_option maxRecDepth 32768 in
private theorem v20 : Fits 44 s20 :=
  finish s20 ⟨128,512,13,16777216,65665,[223697,65665,65665,118988,65665]⟩ [s13] (by decide +kernel) (.cons v13 .nil)

set_option maxRecDepth 32768 in
private theorem v21 : Fits 44 s21 :=
  finish s21 ⟨152,28359,13,536870912,5651273,[1771852,195155,2209346,1306256]⟩ [s12,s15,s18] (by decide +kernel) (.cons v12 (.cons v15 (.cons v18 .nil)))

set_option maxRecDepth 32768 in
private theorem v22 : Fits 44 s22 :=
  finish s22 ⟨114,1824,7,16777216,176603,[33894,18407,40821,18407]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v23 : Fits 44 s23 :=
  finish s23 ⟨128,23690,13,268435456,2825637,[383490,97578,1104673,22664]⟩ [s14] (by decide +kernel) (.cons v14 .nil)

set_option maxRecDepth 32768 in
private theorem v24 : Fits 44 s24 :=
  finish s24 ⟨128,1024,13,16777216,32801,[32801,223697,33894,32801,118988,32801]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v25 : Fits 44 s25 :=
  finish s25 ⟨152,608,13,16777216,176603,[55371,55280,55280,55280,55280]⟩ [s16] (by decide +kernel) (.cons v16 .nil)

set_option maxRecDepth 32768 in
private theorem v26 : Fits 44 s26 :=
  finish s26 ⟨152,30701,13,268435456,2825637,[383490,885926,97578,1104673,17488]⟩ [s17] (by decide +kernel) (.cons v17 .nil)

set_option maxRecDepth 32768 in
private theorem v28 : Fits 45 s28 :=
  finish s28 ⟨128,21904,13,268435456,2825637,[383490,3579140,97578,1104673]⟩ [s19,s21,s23,s26] (by decide +kernel) (.cons v19 (.cons v21 (.cons v23 (.cons v26 .nil))))

set_option maxRecDepth 32768 in
private theorem v29 : Fits 45 s29 :=
  finish s29 ⟨128,512,13,16777216,65665,[65665,223697,65665,65665,118988]⟩ [s20,s24] (by decide +kernel) (.cons v20 (.cons v24 .nil))

set_option maxRecDepth 32768 in
private theorem v30 : Fits 45 s30 :=
  finish s30 ⟨128,512,13,16777216,176603,[223697,65665,65665,65665]⟩ [s22,s25] (by decide +kernel) (.cons v22 (.cons v25 .nil))

set_option maxRecDepth 32768 in
private theorem v31 : Fits 45 s31 :=
  finish s31 ⟨114,912,7,16777216,176603,[36833,36833,36833,36833]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v32 : Fits 45 s32 :=
  finish s32 ⟨128,1024,13,16777216,176603,[32801,223697,33894,32801,32801]⟩ [] (by decide +kernel) .nil

set_option maxRecDepth 32768 in
private theorem v33 (proof47 : Fits 45 s27) : Fits 46 s33 :=
  finish s33 ⟨128,512,13,16777216,176603,[65665,223697,65665,65665]⟩ [s27,s28,s29,s30,s31,s32] (by decide +kernel) (.cons proof47 (.cons v28 (.cons v29 (.cons v30 (.cons v31 (.cons v32 .nil))))))

theorem finish43 (h : Derives 45 47 1 268435456 {13,19,31,43,47}) : Derives 46 43 2 16777216 {13,19,31,43} := by
  have a : ([13,19,31,43,47] : List ℕ).toFinset = ({13,19,31,43,47} : Finset ℕ) := by decide
  have b : ([13,19,31,43] : List ℕ).toFinset = ({13,19,31,43} : Finset ℕ) := by decide
  have hh : Fits 45 s27 := by
    change Derives 45 47 1 268435456 ([13,19,31,43,47] : List ℕ).toFinset
    rw [a]
    exact h
  rw [← b]
  exact v33 hh

end MathFleet.W406.Repaired43.ReflectedOuter
