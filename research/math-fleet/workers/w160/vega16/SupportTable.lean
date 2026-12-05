import SupportFold
import Mathlib.Data.Fin.VecNotation

/-! Each word records a 16-bit support and sixteen three-bit vertex images. -/
namespace W160DefectTransfer.SupportTable

open W160CoreCircle W160VegaRounding

def slot : V → ℕ
  | .inl p => p.val
  | .inr t => 8+t.val

def covered (e : ℕ) (x : V) : Bool := e.testBit (slot x)

def image (e : ℕ) (x : V) : C :=
  ⟨(e >>> (16+3*slot x)) % 8, Nat.mod_lt _ (by decide)⟩

def Valid (e : ℕ) : Prop :=
  ∀ x y : V, covered e x = true → covered e y = true →
      adj x y → coreRel (image e x) (image e y)

instance (e : ℕ) : Decidable (Valid e) := by
  unfold Valid
  infer_instance

def accepts (e : ℕ) : Bool := decide (Valid e)

def rows0 : List ℕ := [17142353849733742399, 6917746708504418303, 975593346351790847, 11562221310213332863, 11530696112821751679, 7138560595862271871, 1634270137372867455, 1630329487698948991]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sound0 : rows0.all accepts = true := by decide +kernel

def rows1 : List ℕ := [1622986939327576447, 1046955016192556671, 11543095315169271423, 11562221430741376959, 11530696233349795775, 11633015275422529471, 1634270257362992063, 1630329607689073599]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sound1 : rows1.all accepts = true := by decide +kernel

def rows2 : List ℕ := [1622987059855620543, 1552256165855919807, 11543095435159396031, 4881948777154721759, 999844042984780767, 600633017525173983, 6940311853812014815, 1338088335529998239]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sound2 : rows2.all accepts = true := by decide +kernel

def rows3 : List ℕ := [9489445331396198047, 6940313092645822447, 4037604289379028975, 4881948641590622191, 1000407132260367343, 999844182306976751, 14188032853728033263, 600632881961074415]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sound3 : rows3.all accepts = true := by decide +kernel

def rows4 : List ℕ := [6940311993134210799, 1292648370059212751, 9282192438688874191, 11543103131539447799, 6632321029375053815, 1634270257161665527, 999844062518178807, 4258157082592737783]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sound4 : rows4.all accepts = true := by decide +kernel

def rows5 : List ℕ := [6940311873345412855, 11835835870632206199, 3894672615995600759, 3939558975340280695, 11912309206714940791, 11835835868753158119, 3894673578068275175, 3939558973461232615]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sound5 : rows5.all accepts = true := by decide +kernel

def rows6 : List ℕ := [11912310168787615207, 17182807233712226247, 6925627063253704699, 6921123463626346491, 11633015516205463547, 975607794915965947, 14177365264879055867, 975598998822975995]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sound6 : rows6.all accepts = true := by decide +kernel

def rows7 : List ℕ := [1552256406638853883, 16741534084139179771, 11845949169011253179, 11916812555978340283, 3929445657814760379, 3894119311282863803, 14445169559595966451, 6564624476674259955]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sound7 : rows7.all accepts = true := by decide +kernel

def rows8 : List ℕ := [6925628025065283581, 6921124425437925373, 11633015378501744637, 975608756727544829, 14177365400446301181, 975599960634554877, 1552256268935134973, 4052220105978011389]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sound8 : rows8.all accepts = true := by decide +kernel

def rows9 : List ℕ := [6606897820090103773, 6610273320762080989, 11845949169007583225, 11916812676237424633, 3929445657811090425, 3894119431541948153, 6921124408224960510, 975599943421590014]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sound9 : rows9.all accepts = true := by decide +kernel

def rows10 : List ℕ := [9476491750000357246, 1335248062086446462, 6596211673026064366, 14476756755947781614, 9263559026703134716, 1263901650121195004, 9164547232123387896, 2821324397878271]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sound10 : rows10.all accepts = true := by decide +kernel

def rows11 : List ℕ := [22562584493635327]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sound11 : rows11.all accepts = true := by decide +kernel

def groups : Fin 12 → List ℕ := ![rows0, rows1, rows2, rows3, rows4, rows5, rows6, rows7, rows8, rows9, rows10, rows11]

theorem groups_sound (k : Fin 12) : (groups k).all accepts = true := by
  fin_cases k
  · exact sound0
  · exact sound1
  · exact sound2
  · exact sound3
  · exact sound4
  · exact sound5
  · exact sound6
  · exact sound7
  · exact sound8
  · exact sound9
  · exact sound10
  · exact sound11

theorem sparse_mask_of_table_entry (w : V → ℝ) (hw : ∀ z, 0 ≤ w z)
    (hn : (∑ z, w z) = 1)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) →
      (∑ x ∈ I, w x) < 2/5)
    (k : Fin 12) (e : ℕ) (he : e ∈ groups k)
    (hcover : ∀ x, 0 < w x → covered e x = true) :
    ∃ (K : Finset V) (j : V), j ∉ K ∧
      (∑ x ∈ K, w x) ≤ 1/2 ∧ 1/2 - (∑ x ∈ K, w x) ≤ w j ∧
      25 * energy (choose w K j) ≤ 1 := by
  have hreject := List.all_eq_true.mp (groups_sound k) e he
  have hv : Valid e := of_decide_eq_true hreject
  apply sparse_mask_of_support_fold (image e) w hw hn hind
  intro x y hxy hx hy
  exact hv x y (hcover x hx) (hcover y hy) hxy

end W160DefectTransfer.SupportTable
