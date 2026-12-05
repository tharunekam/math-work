import FleetHelpers.DegreeCertificate

namespace FleetHelpers.CensusN6E13P0
open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate FleetHelpers.DegreeCertificate
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

def oldVertices : Nat := 5
def baseMask : Nat := 254
def required : Nat := 6
def targetEdges : Nat := 13
def model : LinkCase :=
  ⟨10,4,[[0,2,5],[0,3,6],[1,2,7],[1,3,8],[2,3,9],[4,5,7],[4,6,8]],[126,413,483,492,571,599,627,630,634,667,683,723,725,730,739,746,791,819,822,825,839,867,870,915,917,921,931,937,963,965,993,994,996,1000]⟩
def cuts : List DegreeCut :=
  [⟨[0,1,2,3],1⟩,⟨[0,4,5,6],2⟩,⟨[1,4,7,8],2⟩,⟨[2,5,7,9],2⟩,⟨[3,6,8,9],2⟩]

private def weights : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, w => (w % 128,(w / 128) % 8) :: weights n (w / 1024)

private def t0 := Certificate.leaf (weights 11 410957915357986472775356267496704)
private def t1 := Certificate.leaf (weights 10 246583556090634715935763727616)
private def t2 := Certificate.split 9 t0 t1
private def t3 := Certificate.leaf (weights 10 398809227231421536188845263104)
private def t4 := Certificate.leaf (weights 10 398807888590256085129727444224)
private def t5 := Certificate.split 3 t3 t4
private def t6 := Certificate.leaf (weights 9 239595345324852112557081856)
private def t7 := Certificate.split 5 t5 t6
private def t8 := Certificate.split 7 t2 t7
private def t9 := Certificate.leaf (weights 11 408373219835665539527955240322304)
private def t10 := Certificate.leaf (weights 9 389453738233044925142141184)
private def t11 := Certificate.split 3 t9 t10
private def t12 := Certificate.leaf (weights 9 240804263072890309711103232)
private def t13 := Certificate.split 6 t11 t12
private def t14 := Certificate.leaf (weights 10 405042309460094006469805212928)
private def t15 := Certificate.leaf (weights 7 230804012080216411392)
private def t16 := Certificate.split 5 t14 t15
private def t17 := Certificate.leaf (weights 7 229649958073263196416)
private def t18 := Certificate.split 9 t16 t17
private def t19 := Certificate.leaf (weights 7 229648835475245499648)
private def t20 := Certificate.split 6 t18 t19
private def t21 := Certificate.split 7 t13 t20
private def t22 := Certificate.split 8 t8 t21
private def t23 := Certificate.leaf (weights 11 247407477958766241302933376730496)
private def t24 := Certificate.leaf (weights 10 403804394237430502883978249600)
private def t25 := Certificate.split 5 t23 t24
private def t26 := Certificate.leaf (weights 9 235910698120624990700307712)
private def t27 := Certificate.leaf (weights 8 381496119042547190596864)
private def t28 := Certificate.split 3 t26 t27
private def t29 := Certificate.split 9 t25 t28
private def t30 := Certificate.leaf (weights 9 393280039007467381403551232)
private def t31 := Certificate.split 8 t29 t30
private def t32 := Certificate.leaf (weights 9 545754640109137874917264128)
private def t33 := Certificate.split 6 t31 t32
private def t34 := Certificate.leaf (weights 9 545753452593242899563153152)
private def t35 := Certificate.split 7 t33 t34
private def t36 := Certificate.split 4 t22 t35
private def cx36 : List Row := input model cuts
private def cx35 : List Row := (splitRow 4).flip :: cx36
private def cx34 : List Row := (splitRow 7).flip :: cx35
private def cx33 : List Row := splitRow 7 :: cx35
private def cx32 : List Row := (splitRow 6).flip :: cx33
private def cx31 : List Row := splitRow 6 :: cx33
private def cx30 : List Row := (splitRow 8).flip :: cx31
private def cx29 : List Row := splitRow 8 :: cx31
private def cx28 : List Row := (splitRow 9).flip :: cx29
private def cx27 : List Row := (splitRow 3).flip :: cx28
private def cx26 : List Row := splitRow 3 :: cx28
private def cx25 : List Row := splitRow 9 :: cx29
private def cx24 : List Row := (splitRow 5).flip :: cx25
private def cx23 : List Row := splitRow 5 :: cx25
private def cx22 : List Row := splitRow 4 :: cx36
private def cx21 : List Row := (splitRow 8).flip :: cx22
private def cx20 : List Row := (splitRow 7).flip :: cx21
private def cx19 : List Row := (splitRow 6).flip :: cx20
private def cx18 : List Row := splitRow 6 :: cx20
private def cx17 : List Row := (splitRow 9).flip :: cx18
private def cx16 : List Row := splitRow 9 :: cx18
private def cx15 : List Row := (splitRow 5).flip :: cx16
private def cx14 : List Row := splitRow 5 :: cx16
private def cx13 : List Row := splitRow 7 :: cx21
private def cx12 : List Row := (splitRow 6).flip :: cx13
private def cx11 : List Row := splitRow 6 :: cx13
private def cx10 : List Row := (splitRow 3).flip :: cx11
private def cx9 : List Row := splitRow 3 :: cx11
private def cx8 : List Row := splitRow 8 :: cx22
private def cx7 : List Row := (splitRow 7).flip :: cx8
private def cx6 : List Row := (splitRow 5).flip :: cx7
private def cx5 : List Row := splitRow 5 :: cx7
private def cx4 : List Row := (splitRow 3).flip :: cx5
private def cx3 : List Row := splitRow 3 :: cx5
private def cx2 : List Row := splitRow 7 :: cx8
private def cx1 : List Row := (splitRow 9).flip :: cx2
private def cx0 : List Row := splitRow 9 :: cx2
private theorem v0 : check cx0 t0 = true := by decide +kernel
private theorem v1 : check cx1 t1 = true := by decide +kernel
private theorem v2 : check cx2 t2 = true := Bool.and_eq_true_iff.mpr ⟨v0,v1⟩
private theorem v3 : check cx3 t3 = true := by decide +kernel
private theorem v4 : check cx4 t4 = true := by decide +kernel
private theorem v5 : check cx5 t5 = true := Bool.and_eq_true_iff.mpr ⟨v3,v4⟩
private theorem v6 : check cx6 t6 = true := by decide +kernel
private theorem v7 : check cx7 t7 = true := Bool.and_eq_true_iff.mpr ⟨v5,v6⟩
private theorem v8 : check cx8 t8 = true := Bool.and_eq_true_iff.mpr ⟨v2,v7⟩
private theorem v9 : check cx9 t9 = true := by decide +kernel
private theorem v10 : check cx10 t10 = true := by decide +kernel
private theorem v11 : check cx11 t11 = true := Bool.and_eq_true_iff.mpr ⟨v9,v10⟩
private theorem v12 : check cx12 t12 = true := by decide +kernel
private theorem v13 : check cx13 t13 = true := Bool.and_eq_true_iff.mpr ⟨v11,v12⟩
private theorem v14 : check cx14 t14 = true := by decide +kernel
private theorem v15 : check cx15 t15 = true := by decide +kernel
private theorem v16 : check cx16 t16 = true := Bool.and_eq_true_iff.mpr ⟨v14,v15⟩
private theorem v17 : check cx17 t17 = true := by decide +kernel
private theorem v18 : check cx18 t18 = true := Bool.and_eq_true_iff.mpr ⟨v16,v17⟩
private theorem v19 : check cx19 t19 = true := by decide +kernel
private theorem v20 : check cx20 t20 = true := Bool.and_eq_true_iff.mpr ⟨v18,v19⟩
private theorem v21 : check cx21 t21 = true := Bool.and_eq_true_iff.mpr ⟨v13,v20⟩
private theorem v22 : check cx22 t22 = true := Bool.and_eq_true_iff.mpr ⟨v8,v21⟩
private theorem v23 : check cx23 t23 = true := by decide +kernel
private theorem v24 : check cx24 t24 = true := by decide +kernel
private theorem v25 : check cx25 t25 = true := Bool.and_eq_true_iff.mpr ⟨v23,v24⟩
private theorem v26 : check cx26 t26 = true := by decide +kernel
private theorem v27 : check cx27 t27 = true := by decide +kernel
private theorem v28 : check cx28 t28 = true := Bool.and_eq_true_iff.mpr ⟨v26,v27⟩
private theorem v29 : check cx29 t29 = true := Bool.and_eq_true_iff.mpr ⟨v25,v28⟩
private theorem v30 : check cx30 t30 = true := by decide +kernel
private theorem v31 : check cx31 t31 = true := Bool.and_eq_true_iff.mpr ⟨v29,v30⟩
private theorem v32 : check cx32 t32 = true := by decide +kernel
private theorem v33 : check cx33 t33 = true := Bool.and_eq_true_iff.mpr ⟨v31,v32⟩
private theorem v34 : check cx34 t34 = true := by decide +kernel
private theorem v35 : check cx35 t35 = true := Bool.and_eq_true_iff.mpr ⟨v33,v34⟩
private theorem v36 : check cx36 t36 = true := Bool.and_eq_true_iff.mpr ⟨v22,v35⟩

theorem reject (x : List Int) (h : Holds (input model cuts) x) : False := sound t36 v36 h

theorem classify (m : Nat) (count : (present model.size m).length = required)
    (hit : ∀ q ∈ model.clauses, ∃ i ∈ q, i < model.size ∧ m.testBit i = false)
    (degrees : ∀ d ∈ cuts, d.minimum ≤ degreeCount model.size m d.star) :
    ∃ a ∈ model.listed, present model.size a = present model.size m := by
  apply DegreeCertificate.forced_link model cuts m reject
  · rw [count]
    decide
  · rw [count]
    decide
  · exact hit
  · exact degrees

#print axioms classify
end FleetHelpers.CensusN6E13P0
