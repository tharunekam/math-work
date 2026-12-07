import FiveColourEmbedding
import TwelveTenTableCoverage

namespace Erdos132.FiveHereditary
open Erdos132.PatternRestriction (Colouring Embedding Realizable label restrict_realization)
open Erdos132.TenPhysicalProfile (TenTableCoverage allWords)

def FramedBy {n : Nat} (words : List Nat) (c : Colouring n 5) : Prop :=
  ∃ w ∈ words, Nonempty (Embedding (Erdos132.FiveColourEmbedding.hue w) c)

def Covers (n : Nat) (words : List Nat) : Prop :=
  ∀ c : Colouring n 5, Realizable c → FramedBy words c

def pull {m n : Nat} (s : Fin m ↪ Fin n) (c : Colouring n 5) : Colouring m 5 :=
  fun i j => label c (s i) (s j)

private theorem symmetric_label {n : Nat} (c : Colouring n 5) (i j : Fin n) :
    label c i j = label c j i := by
  simp only [label,min_comm i j,max_comm i j]

def inclusion {m n : Nat} (s : Fin m ↪ Fin n) (c : Colouring n 5) : Embedding (pull s c) c where
  site := s
  colour := Function.Embedding.refl _
  edges := by
    intro i j ne
    change label c (s i) (s j) = label c (s (min i j)) (s (max i j))
    rcases le_total i j with h | h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h]
      exact symmetric_label c (s i) (s j)

/-- Test every one-site deletion up to both vertex and hue reindexing. -/
def Step (n : Nat) (old new : List Nat) : Prop :=
  ∀ c : Colouring (n+1) 5, Realizable c →
    (∀ s : Fin n ↪ Fin (n+1), FramedBy old (pull s c)) → FramedBy new c

theorem advance {n : Nat} {old new : List Nat} (prev : Covers n old)
    (step : Step n old new) : Covers (n+1) new := by
  intro c real
  exact step c real (fun s => prev (pull s c) (restrict_realization (inclusion s c) real))

/-- The first integer has five-adic edge digits and the second has three-bit edge digits. -/
def chartPairs : List (Nat × Nat) := [
  (7096321662501520468245525679525, 6220976632628079366950620649261798072896),
  (26722676627096501417758237773400, 24015254097021868431989039858001598030912),
  (21554424119877811190690109192775, 18753479194720039446434300391526037763136),
  (7096286054349068021499431774025, 6220974923499664557548815667805272486976),
  (21318159181427892877623347433380, 18667086838533298466554284938183535866888),
  (24664211841244668476867677339030, 22737135905615809098996298515844248478792),
  (11645795623374204410515454682780, 10985101854897587259017875183457189078088),
  (4585921428728886672807779211305, 2727750453569546530244972899237138346120),
  (28330546975986062133928627186430, 24867950289209901540920671380783045423752),
  (7109836893468419047843570057180, 6222680958421438791960069487783014405256),
  (7123812307963291088691452859805, 6224970841144832277676123326735503328904),
  (13992651675531347162362094359805, 12360873549014022461626864809505583007368),
  (787190189248703531889189200430, 278213702332342817273379129339686028936),
  (21356324308204123328883987919805, 18677055344309319785359320561708825974408),
  (28417745237134253521866033388555, 24888881128864776962660329717763964016264),
  (28419080763070399120113442935430, 24889014137123836973964424814422236206728),
  (21318459144217423258483511092305, 18667105256117142888452999810066047706760),
  (7100116120326674983269642852930, 6221314410474102681488358741635064481416),
  (28394377636662685747039192165430, 24885235851813222776413799539385526208136)]

def tenModels : List Nat := chartPairs.map Prod.snd

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem chart_checks (r : Nat × Nat) (hr : r ∈ chartPairs) :
    r.1 ∈ allWords ∧ ∀ i j : Fin 10,
      Erdos132.ElevenAxialCharts.hue r.1 i j = Erdos132.FiveColourEmbedding.hue r.2 i j := by
  simp only [chartPairs,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

/-- Change the numerical packing without changing either finite map in an embedding. -/
theorem ten_of_packed (cov : Covers 10 tenModels) : TenTableCoverage := by
  intro c real _
  obtain ⟨o,ho,embedding⟩ := cov c real
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp ho
  obtain ⟨listed,edge⟩ := chart_checks r hr
  have same : (Erdos132.ElevenAxialCharts.hue r.1 : Colouring 10 5) =
      Erdos132.FiveColourEmbedding.hue r.2 := funext (fun i => funext (edge i))
  refine ⟨r.1,listed,?_⟩
  rw [same,eq]
  exact embedding

theorem ten_of_hereditary {s6 s7 s8 s9 : List Nat} (six : Covers 6 s6)
    (s67 : Step 6 s6 s7) (s78 : Step 7 s7 s8) (s89 : Step 8 s8 s9)
    (s910 : Step 9 s9 tenModels) : TenTableCoverage :=
  ten_of_packed (advance (advance (advance (advance six s67) s78) s89) s910)

end Erdos132.FiveHereditary
#print axioms Erdos132.FiveHereditary.advance
#print axioms Erdos132.FiveHereditary.ten_of_hereditary
