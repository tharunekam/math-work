import Extension

namespace W9061608.LongestExtension.Examples

open W402.LongestPath SimpleGraph

private def diagram1 : Diagram where
  size := 17
  edge i j := (pathDiagram 17).edge i j || decide ((i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) ∨ (i = 2 ∧ j = 7) ∨ (i = 7 ∧ j = 2) ∨ (i = 0 ∧ j = 8) ∨ (i = 8 ∧ j = 0) ∨ (i = 8 ∧ j = 16) ∨ (i = 16 ∧ j = 8))
  marked _ := false

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check1 : check diagram1 17 ⟨1,by decide⟩ [16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1] = true := by
  decide +kernel

theorem covers1 {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (real : diagram1.Real G.Adj (fun v => G.degree v))
    (maximal : ∀ ys : List V, ys.Nodup → ys.IsChain G.Adj → ys.length ≤ 17)
    (floor : ∀ v, 2 ≤ G.degree v) (free : ∀ e : Nat, 2 ≤ e → ¬ cycleGraph (2^e) ⊑ G) :
    ∀ w : V, G.Adj (real.name ⟨1,by decide⟩) w → ∃ i, real.name i = w :=
  covered_of_check G real 17 _ _ check1 maximal floor free

private def diagram5 : Diagram where
  size := 17
  edge i j := (pathDiagram 17).edge i j || decide ((i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) ∨ (i = 2 ∧ j = 7) ∨ (i = 7 ∧ j = 2) ∨ (i = 0 ∧ j = 8) ∨ (i = 8 ∧ j = 0) ∨ (i = 8 ∧ j = 16) ∨ (i = 16 ∧ j = 8) ∨ (i = 11 ∧ j = 16) ∨ (i = 16 ∧ j = 11))
  marked _ := false

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check5 : check diagram5 17 ⟨5,by decide⟩ [16,15,14,13,12,11,10,9,8,0,4,3,2,7,6,5] = true := by
  decide +kernel

theorem covers5 {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (real : diagram5.Real G.Adj (fun v => G.degree v))
    (maximal : ∀ ys : List V, ys.Nodup → ys.IsChain G.Adj → ys.length ≤ 17)
    (floor : ∀ v, 2 ≤ G.degree v) (free : ∀ e : Nat, 2 ≤ e → ¬ cycleGraph (2^e) ⊑ G) :
    ∀ w : V, G.Adj (real.name ⟨5,by decide⟩) w → ∃ i, real.name i = w :=
  covered_of_check G real 17 _ _ check5 maximal floor free

private def diagram6 : Diagram where
  size := 17
  edge i j := (pathDiagram 17).edge i j || decide ((i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) ∨ (i = 2 ∧ j = 7) ∨ (i = 7 ∧ j = 2) ∨ (i = 9 ∧ j = 13) ∨ (i = 13 ∧ j = 9) ∨ (i = 8 ∧ j = 16) ∨ (i = 16 ∧ j = 8) ∨ (i = 11 ∧ j = 16) ∨ (i = 16 ∧ j = 11))
  marked _ := false

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check6 : check diagram6 17 ⟨6,by decide⟩ [16,15,14,13,12,11,10,9,8,7,2,1,0,4,5,6] = true := by
  decide +kernel

theorem covers6 {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (real : diagram6.Real G.Adj (fun v => G.degree v))
    (maximal : ∀ ys : List V, ys.Nodup → ys.IsChain G.Adj → ys.length ≤ 17)
    (floor : ∀ v, 2 ≤ G.degree v) (free : ∀ e : Nat, 2 ≤ e → ¬ cycleGraph (2^e) ⊑ G) :
    ∀ w : V, G.Adj (real.name ⟨6,by decide⟩) w → ∃ i, real.name i = w :=
  covered_of_check G real 17 _ _ check6 maximal floor free

private def diagram10 : Diagram where
  size := 17
  edge i j := (pathDiagram 17).edge i j || decide ((i = 0 ∧ j = 8) ∨ (i = 8 ∧ j = 0) ∨ (i = 9 ∧ j = 13) ∨ (i = 13 ∧ j = 9) ∨ (i = 8 ∧ j = 16) ∨ (i = 16 ∧ j = 8) ∨ (i = 11 ∧ j = 16) ∨ (i = 16 ∧ j = 11))
  marked _ := false

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check10 : check diagram10 17 ⟨10,by decide⟩ [7,6,5,4,3,2,1,0,8,16,15,14,13,12,11,10] = true := by
  decide +kernel

theorem covers10 {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (real : diagram10.Real G.Adj (fun v => G.degree v))
    (maximal : ∀ ys : List V, ys.Nodup → ys.IsChain G.Adj → ys.length ≤ 17)
    (floor : ∀ v, 2 ≤ G.degree v) (free : ∀ e : Nat, 2 ≤ e → ¬ cycleGraph (2^e) ⊑ G) :
    ∀ w : V, G.Adj (real.name ⟨10,by decide⟩) w → ∃ i, real.name i = w :=
  covered_of_check G real 17 _ _ check10 maximal floor free

private def diagram14 : Diagram where
  size := 17
  edge i j := (pathDiagram 17).edge i j || decide ((i = 2 ∧ j = 7) ∨ (i = 7 ∧ j = 2) ∨ (i = 0 ∧ j = 8) ∨ (i = 8 ∧ j = 0) ∨ (i = 9 ∧ j = 13) ∨ (i = 13 ∧ j = 9) ∨ (i = 8 ∧ j = 16) ∨ (i = 16 ∧ j = 8) ∨ (i = 11 ∧ j = 16) ∨ (i = 16 ∧ j = 11))
  marked _ := false

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check14 : check diagram14 17 ⟨14,by decide⟩ [7,6,5,4,3,2,1,0,8,9,13,12,11,16,15,14] = true := by
  decide +kernel

theorem covers14 {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (real : diagram14.Real G.Adj (fun v => G.degree v))
    (maximal : ∀ ys : List V, ys.Nodup → ys.IsChain G.Adj → ys.length ≤ 17)
    (floor : ∀ v, 2 ≤ G.degree v) (free : ∀ e : Nat, 2 ≤ e → ¬ cycleGraph (2^e) ⊑ G) :
    ∀ w : V, G.Adj (real.name ⟨14,by decide⟩) w → ∃ i, real.name i = w :=
  covered_of_check G real 17 _ _ check14 maximal floor free

private def diagram15 : Diagram where
  size := 17
  edge i j := (pathDiagram 17).edge i j || decide ((i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) ∨ (i = 2 ∧ j = 7) ∨ (i = 7 ∧ j = 2) ∨ (i = 0 ∧ j = 8) ∨ (i = 8 ∧ j = 0) ∨ (i = 9 ∧ j = 13) ∨ (i = 13 ∧ j = 9) ∨ (i = 11 ∧ j = 16) ∨ (i = 16 ∧ j = 11))
  marked _ := false

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check15 : check diagram15 17 ⟨15,by decide⟩ [7,6,5,4,3,2,1,0,8,9,10,11,12,13,14,15] = true := by
  decide +kernel

theorem covers15 {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (real : diagram15.Real G.Adj (fun v => G.degree v))
    (maximal : ∀ ys : List V, ys.Nodup → ys.IsChain G.Adj → ys.length ≤ 17)
    (floor : ∀ v, 2 ≤ G.degree v) (free : ∀ e : Nat, 2 ≤ e → ¬ cycleGraph (2^e) ⊑ G) :
    ∀ w : V, G.Adj (real.name ⟨15,by decide⟩) w → ∃ i, real.name i = w :=
  covered_of_check G real 17 _ _ check15 maximal floor free

end W9061608.LongestExtension.Examples

