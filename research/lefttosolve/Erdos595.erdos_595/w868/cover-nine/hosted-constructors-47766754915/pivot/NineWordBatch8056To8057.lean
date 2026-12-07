module
prelude
public import W868Draft.NineMaskWordLeaves
public import W868Draft.NineMaskPivot
public import W868Draft.NineCatalogueData

@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024


namespace W868.NineMasks.WordCore49308035104
open W868.NineMasks W868.NineMasks.Words W868.CoverSearch W868.PositiveCover
private def triangles : List Triple := [(0,6,7),(0,7,8),(1,5,8),(1,7,8),(2,7,8),(3,5,6),(4,5,6),(4,5,8),(4,6,7),(4,7,8)]
private theorem triangles_valid : ∀ t ∈ triangles, Triangle 49308035104 t := by
  intro t ht
  simp only [triangles,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem gate_code : legalWord triangles = 3121748737113544418844762409743736348160604287322385299525250920459642475194616751369330758965775051218161451528415112081506687584955461319786495 := by decide
private theorem proper187524 : Proper 49308035104 187524 := by decide
private theorem blocker187524 : blockWord 187524 = 13407803918495709009390879034170652874180179766550702102535850343265717859508450305518399375321856625944320926097668324299665392704618246123647252851326976 := by decide
private theorem proper187540 : Proper 49308035104 187540 := by decide
private theorem blocker187540 : blockWord 187540 = 13407739735345499568923243532522272874731315312277308845278592736243443604093151332934833806189591692601699560456956841482927737881382527519097201266524160 := by decide
private theorem proper189456 : Proper 49308035104 189456 := by decide
private theorem blocker189456 : blockWord 189456 = 13407807876689239464949846090332348532584023798504482044537224500126420673204671541521730996733157407942263289478562830746915170241841986550497535617662976 := by decide
private theorem proper227392 : Proper 49308035104 227392 := by decide
private theorem blocker227392 : blockWord 227392 = 13407807124531471118774867982387943104772691970405480677399807878862445987227009266879294359443353891412306281261929053766729845012482060273393970096111616 := by decide
private theorem proper235536 : Proper 49308035104 235536 := by decide
private theorem blocker235536 : blockWord 235536 = 13407807876872871731803143529909478662831748128056152725127334276200050362701342147037198325955733407518970665758438206090861549459394665136409669256871936 := by decide
private theorem proper242052 : Proper 49308035104 242052 := by decide
private theorem blocker242052 : blockWord 242052 = 13407767013123128012111941735367262311346125723023735606416048671395293167979184299873208594334787417713969436704725314029843591236970963880733162094985216 := by decide
private theorem proper242068 : Proper 49308035104 242068 := by decide
private theorem blocker242068 : blockWord 242068 = 13407805522033881582485859015490783742660566815729051813189953530870801013754865159326104727619303706604379332731637202644957262080794616447380766106583040 := by decide
private theorem proper243776 : Proper 49308035104 243776 := by decide
private theorem blocker243776 : blockWord 243776 = 13355636671903596059459206819035336109009237863496538355641019871203729049057696449467182839951394461405380693544286228968726199300958630003202020276699136 := by decide
private theorem proper243780 : Proper 49308035104 243780 := by decide
private theorem blocker243780 : blockWord 243780 = 13397369829843183165949058994887356145886405854029463514967412878872442503099288074046153019832361890477414603729100832613664197736378448172224043670306816 := by decide

private theorem node1 : Task 49308035104 triangles [] 9 0 := by
  apply zero_count 227392
  refine ⟨proper227392,?_⟩
  intro s hs
  exact False.elim (List.not_mem_nil hs)

private def node2Entries : List WordLeaves.Entry := [(187524,1,13407803918495709009390879034170652874180179766550702102535850343265717859508450305518399375321856625944320926097668324299665392704618246123647252851326976),(242068,1,13407805522033881582485859015490783742660566815729051813189953530870801013754865159326104727619303706604379332731637202644957262080794616447380766106583040)]

private theorem node2 : Task 49308035104 triangles [] 9 1 := by
  refine WordLeaves.weighted node2Entries 3121748737113544418844762409743736348160604287322385299525250920459642475194616751369330758965775051218161451528415112081506687584955461319786495 ?_ ?_ gate_code 0 1 (by decide) ?_ (by decide)
  ·
    intro p hp
    simp only [node2Entries,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    ·
      exact blocker187524
    ·
      exact blocker242068
  ·
    intro p hp
    simp only [node2Entries,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    ·
      refine ⟨proper187524,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
    ·
      refine ⟨proper242068,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
  · decide

private def node4Entries : List WordLeaves.Entry := [(243780,1,13397369829843183165949058994887356145886405854029463514967412878872442503099288074046153019832361890477414603729100832613664197736378448172224043670306816),(187524,1,13407803918495709009390879034170652874180179766550702102535850343265717859508450305518399375321856625944320926097668324299665392704618246123647252851326976),(187540,1,13407739735345499568923243532522272874731315312277308845278592736243443604093151332934833806189591692601699560456956841482927737881382527519097201266524160)]

private theorem node4 : Task 49308035104 triangles [226] 5 1 := by
  refine WordLeaves.weighted node4Entries 3121748737113544418844762409743736348160604287322385299525250920459642475194616751369330758965775051218161451528415112081506687584955461319786495 ?_ ?_ gate_code 0 2 (by decide) ?_ (by decide)
  ·
    intro p hp
    simp only [node4Entries,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    ·
      exact blocker243780
    ·
      exact blocker187524
    ·
      exact blocker187540
  ·
    intro p hp
    simp only [node4Entries,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    ·
      refine ⟨proper243780,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
    ·
      refine ⟨proper187524,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
    ·
      refine ⟨proper187540,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
  · decide

private def node5Entries : List WordLeaves.Entry := [(189456,1,13407807876689239464949846090332348532584023798504482044537224500126420673204671541521730996733157407942263289478562830746915170241841986550497535617662976),(235536,1,13407807876872871731803143529909478662831748128056152725127334276200050362701342147037198325955733407518970665758438206090861549459394665136409669256871936)]

private theorem node5 : Task 49308035104 triangles [228] 5 1 := by
  refine WordLeaves.weighted node5Entries 3121748737113544418844762409743736348160604287322385299525250920459642475194616751369330758965775051218161451528415112081506687584955461319786495 ?_ ?_ gate_code 0 1 (by decide) ?_ (by decide)
  ·
    intro p hp
    simp only [node5Entries,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    ·
      exact blocker189456
    ·
      exact blocker235536
  ·
    intro p hp
    simp only [node5Entries,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    ·
      refine ⟨proper189456,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
    ·
      refine ⟨proper235536,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
  · decide

private def node6Entries : List WordLeaves.Entry := [(187524,1,13407803918495709009390879034170652874180179766550702102535850343265717859508450305518399375321856625944320926097668324299665392704618246123647252851326976),(242068,1,13407805522033881582485859015490783742660566815729051813189953530870801013754865159326104727619303706604379332731637202644957262080794616447380766106583040)]

private theorem node6 : Task 49308035104 triangles [297] 5 1 := by
  refine WordLeaves.weighted node6Entries 3121748737113544418844762409743736348160604287322385299525250920459642475194616751369330758965775051218161451528415112081506687584955461319786495 ?_ ?_ gate_code 0 1 (by decide) ?_ (by decide)
  ·
    intro p hp
    simp only [node6Entries,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    ·
      exact blocker187524
    ·
      exact blocker242068
  ·
    intro p hp
    simp only [node6Entries,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    ·
      refine ⟨proper187524,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
    ·
      refine ⟨proper242068,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
  · decide

private def node7Entries : List WordLeaves.Entry := [(189456,1,13407807876689239464949846090332348532584023798504482044537224500126420673204671541521730996733157407942263289478562830746915170241841986550497535617662976),(187540,1,13407739735345499568923243532522272874731315312277308845278592736243443604093151332934833806189591692601699560456956841482927737881382527519097201266524160)]

private theorem node7 : Task 49308035104 triangles [300] 5 1 := by
  refine WordLeaves.weighted node7Entries 3121748737113544418844762409743736348160604287322385299525250920459642475194616751369330758965775051218161451528415112081506687584955461319786495 ?_ ?_ gate_code 0 1 (by decide) ?_ (by decide)
  ·
    intro p hp
    simp only [node7Entries,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    ·
      exact blocker189456
    ·
      exact blocker187540
  ·
    intro p hp
    simp only [node7Entries,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    ·
      refine ⟨proper189456,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
    ·
      refine ⟨proper187540,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
  · decide

private def node8Entries : List WordLeaves.Entry := [(243776,1,13355636671903596059459206819035336109009237863496538355641019871203729049057696449467182839951394461405380693544286228968726199300958630003202020276699136),(187540,1,13407739735345499568923243532522272874731315312277308845278592736243443604093151332934833806189591692601699560456956841482927737881382527519097201266524160)]

private theorem node8 : Task 49308035104 triangles [230] 4 1 := by
  refine WordLeaves.weighted node8Entries 3121748737113544418844762409743736348160604287322385299525250920459642475194616751369330758965775051218161451528415112081506687584955461319786495 ?_ ?_ gate_code 0 1 (by decide) ?_ (by decide)
  ·
    intro p hp
    simp only [node8Entries,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    ·
      exact blocker243776
    ·
      exact blocker187540
  ·
    intro p hp
    simp only [node8Entries,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    ·
      refine ⟨proper243776,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
    ·
      refine ⟨proper187540,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
  · decide

private def node9Entries : List WordLeaves.Entry := [(187524,1,13407803918495709009390879034170652874180179766550702102535850343265717859508450305518399375321856625944320926097668324299665392704618246123647252851326976),(242052,1,13407767013123128012111941735367262311346125723023735606416048671395293167979184299873208594334787417713969436704725314029843591236970963880733162094985216)]

private theorem node9 : Task 49308035104 triangles [301] 4 1 := by
  refine WordLeaves.weighted node9Entries 3121748737113544418844762409743736348160604287322385299525250920459642475194616751369330758965775051218161451528415112081506687584955461319786495 ?_ ?_ gate_code 0 1 (by decide) ?_ (by decide)
  ·
    intro p hp
    simp only [node9Entries,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    ·
      exact blocker187524
    ·
      exact blocker242052
  ·
    intro p hp
    simp only [node9Entries,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    ·
      refine ⟨proper187524,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
    ·
      refine ⟨proper242052,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
  · decide

private theorem node3 : Task 49308035104 triangles [] 9 2 := by
  refine pivot 227392 ?_ ?_
  ·
    refine ⟨proper227392,?_⟩
    intro s hs
    exact False.elim (List.not_mem_nil hs)
  · intro s hit floor bound
    have choices : ∀ s : Mask, (3121748737113544418844762409743736348160604287322385299525250920459642475194616751369330758965775051218161451528415112081506687584955461319786495 : Nat).testBit s.val = true →
        (13407807124531471118774867982387943104772691970405480677399807878862445987227009266879294359443353891412306281261929053766729845012482060273393970096111616 : Nat).testBit s.val = true →
        4 ≤ fastCost s → fastCost s + 4*1 ≤ 9 →
        s.val = 226 ∨ s.val = 228 ∨ s.val = 297 ∨ s.val = 300 ∨ s.val = 230 ∨ s.val = 301 := by decide
    have allowed := legalWord_true s.val s.property
    rw [gate_code] at allowed
    have hitWord : (13407807124531471118774867982387943104772691970405480677399807878862445987227009266879294359443353891412306281261929053766729845012482060273393970096111616 : Nat).testBit s.val.val = true := by
      rw [←blocker227392,blockWord_bit]
      exact hit
    have low : 4 ≤ fastCost s.val := by rw [fastCost_eq]; exact floor
    have high : fastCost s.val + 4*1 ≤ 9 := by
      rw [fastCost_eq]
      exact bound
    have chosen := choices s.val allowed hitWord low high
    rcases chosen with h | h | h | h | h | h
    · have eq : s.val = (226 : Mask) := Fin.ext h
      change Task _ _ (s.val :: _) (_ - cost s.val) _
      rw [eq]
      exact node4
    · have eq : s.val = (228 : Mask) := Fin.ext h
      change Task _ _ (s.val :: _) (_ - cost s.val) _
      rw [eq]
      exact node5
    · have eq : s.val = (297 : Mask) := Fin.ext h
      change Task _ _ (s.val :: _) (_ - cost s.val) _
      rw [eq]
      exact node6
    · have eq : s.val = (300 : Mask) := Fin.ext h
      change Task _ _ (s.val :: _) (_ - cost s.val) _
      rw [eq]
      exact node7
    · have eq : s.val = (230 : Mask) := Fin.ext h
      change Task _ _ (s.val :: _) (_ - cost s.val) _
      rw [eq]
      exact node8
    · have eq : s.val = (301 : Mask) := Fin.ext h
      change Task _ _ (s.val :: _) (_ - cost s.val) _
      rw [eq]
      exact node9

theorem checked : Result 49308035104 (28-edgeCount 49308035104) := by
  have count : edgeCount 49308035104 = 19 := by decide
  rw [count]
  apply finish triangles triangles_valid
  intro m hm
  match m with
  | 0 => exact node1
  | 1 => exact node2
  | 2 => exact node3
  | k+3 => omega

end W868.NineMasks.WordCore49308035104

#print axioms W868.NineMasks.WordCore49308035104.checked

namespace W868.NineMasks.WordBatches

theorem checked_8056_8057 (k : Fin 14664)
    (lower : 8056 ≤ k.val) (upper : k.val < 8057) :
    Result (W868.NineCatalogue.table9 k) (28-edgeCount (W868.NineCatalogue.table9 k)) := by
  have choices : k.val = 8056 := by omega
  have exactIndex : k = ⟨8056,by decide⟩ := Fin.ext choices
  subst k
  have entry : W868.NineCatalogue.table9 ⟨8056,by decide⟩ = 49308035104 := by decide
  rw [entry]
  exact W868.NineMasks.WordCore49308035104.checked

end W868.NineMasks.WordBatches

#print axioms W868.NineMasks.WordBatches.checked_8056_8057
