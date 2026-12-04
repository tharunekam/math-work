import PageCheck
import DecodeTree

namespace W40Scheduled_n00039
open W40PackedBoard W40Numerals W40Coloring W40Rules W40Bridge

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
private def n00039p0 : Array Nat := #[0x22549c2b7e3491a5]
def n00039 : Tape := #[n00039p0]

def cube : List Lit := [(0,false),(404,false),(506,false)]

private def page0 :
    {ps : W40PageCheck.Page // W40PageCheck.lookup (W40Grouped.pages true true 3 cube) 0 = ps} := by
  refine ⟨?w, ?p⟩
  case p => conv => lhs; reduce
private def page1 :
    {ps : W40PageCheck.Page // W40PageCheck.lookup (W40Grouped.pages true true 3 cube) 1 = ps} := by
  refine ⟨?w, ?p⟩
  case p => conv => lhs; reduce
private def page2 :
    {ps : W40PageCheck.Page // W40PageCheck.lookup (W40Grouped.pages true true 3 cube) 2 = ps} := by
  refine ⟨?w, ?p⟩
  case p => conv => lhs; reduce
private def page3 :
    {ps : W40PageCheck.Page // W40PageCheck.lookup (W40Grouped.pages true true 3 cube) 3 = ps} := by
  refine ⟨?w, ?p⟩
  case p => conv => lhs; reduce
private def page4 :
    {ps : W40PageCheck.Page // W40PageCheck.lookup (W40Grouped.pages true true 3 cube) 4 = ps} := by
  refine ⟨?w, ?p⟩
  case p => conv => lhs; reduce
private def page5 :
    {ps : W40PageCheck.Page // W40PageCheck.lookup (W40Grouped.pages true true 3 cube) 5 = ps} := by
  refine ⟨?w, ?p⟩
  case p => conv => lhs; reduce
private def page6 :
    {ps : W40PageCheck.Page // W40PageCheck.lookup (W40Grouped.pages true true 3 cube) 6 = ps} := by
  refine ⟨?w, ?p⟩
  case p => conv => lhs; reduce
private def page7 :
    {ps : W40PageCheck.Page // W40PageCheck.lookup (W40Grouped.pages true true 3 cube) 7 = ps} := by
  refine ⟨?w, ?p⟩
  case p => conv => lhs; reduce
private def page8 :
    {ps : W40PageCheck.Page // W40PageCheck.lookup (W40Grouped.pages true true 3 cube) 8 = ps} := by
  refine ⟨?w, ?p⟩
  case p => conv => lhs; reduce
private def page9 :
    {ps : W40PageCheck.Page // W40PageCheck.lookup (W40Grouped.pages true true 3 cube) 9 = ps} := by
  refine ⟨?w, ?p⟩
  case p => conv => lhs; reduce
private def page10 :
    {ps : W40PageCheck.Page // W40PageCheck.lookup (W40Grouped.pages true true 3 cube) 10 = ps} := by
  refine ⟨?w, ?p⟩
  case p => conv => lhs; reduce
private def page11 :
    {ps : W40PageCheck.Page // W40PageCheck.lookup (W40Grouped.pages true true 3 cube) 11 = ps} := by
  refine ⟨?w, ?p⟩
  case p => conv => lhs; reduce
private def page12 :
    {ps : W40PageCheck.Page // W40PageCheck.lookup (W40Grouped.pages true true 3 cube) 12 = ps} := by
  refine ⟨?w, ?p⟩
  case p => conv => lhs; reduce
private def page13 :
    {ps : W40PageCheck.Page // W40PageCheck.lookup (W40Grouped.pages true true 3 cube) 13 = ps} := by
  refine ⟨?w, ?p⟩
  case p => conv => lhs; reduce
private def page14 :
    {ps : W40PageCheck.Page // W40PageCheck.lookup (W40Grouped.pages true true 3 cube) 14 = ps} := by
  refine ⟨?w, ?p⟩
  case p => conv => lhs; reduce
private def page15 :
    {ps : W40PageCheck.Page // W40PageCheck.lookup (W40Grouped.pages true true 3 cube) 15 = ps} := by
  refine ⟨?w, ?p⟩
  case p => conv => lhs; reduce
private def page16 :
    {ps : W40PageCheck.Page // W40PageCheck.lookup (W40Grouped.pages true true 3 cube) 16 = ps} := by
  refine ⟨?w, ?p⟩
  case p => conv => lhs; reduce
private def page17 :
    {ps : W40PageCheck.Page // W40PageCheck.lookup (W40Grouped.pages true true 3 cube) 17 = ps} := by
  refine ⟨?w, ?p⟩
  case p => conv => lhs; reduce
private def page18 :
    {ps : W40PageCheck.Page // W40PageCheck.lookup (W40Grouped.pages true true 3 cube) 18 = ps} := by
  refine ⟨?w, ?p⟩
  case p => conv => lhs; reduce
private def page19 :
    {ps : W40PageCheck.Page // W40PageCheck.lookup (W40Grouped.pages true true 3 cube) 19 = ps} := by
  refine ⟨?w, ?p⟩
  case p => conv => lhs; reduce

private def page : W40PageCheck.Pages
  | 0 => page0.val
  | 1 => page1.val
  | 2 => page2.val
  | 3 => page3.val
  | 4 => page4.val
  | 5 => page5.val
  | 6 => page6.val
  | 7 => page7.val
  | 8 => page8.val
  | 9 => page9.val
  | 10 => page10.val
  | 11 => page11.val
  | 12 => page12.val
  | 13 => page13.val
  | 14 => page14.val
  | 15 => page15.val
  | 16 => page16.val
  | 17 => page17.val
  | 18 => page18.val
  | 19 => page19.val
  | _ => []

def treeCache : {t : Tree // ((readTree n00039 6 {}).map Prod.fst).getD .leaf = t} := by
  refine ⟨?w, ?p⟩
  case p => conv => lhs; reduce
def tree := treeCache.val
def scheduleCode : Nat := 0x3dec4b9c56ad631340d8c5ad3c2056163050dcc6100c585ef2294948dcd69231630e51a0e3385308184111528088d080a72

theorem checked : W40PageCheck.check page tree 5 79 scheduleCode = true := by
  apply W40PageCheck.beginState
  · conv => lhs; reduce
  iterate 79
    apply W40PageCheck.step
    · conv => lhs; reduce
  decide +kernel

private theorem models {h : Coloring} (hp : Packet h) (hn : ¬ Outcome h)
    (hu : UnitsHold h (W40Cases.unitsFor true true))
    (path : ∀ l ∈ cube, denseValue h l.1 = l.2) (i : Nat) (c : List Lit)
    (hc : c ∈ page i) : modelsClause (denseValue h) c := by
  have hs := W40PageCheck.models_lookup (ps := W40Grouped.pages true true 3 cube)
    (W40Grouped.formula_sound (group := 3) hp hn hu path)
  unfold page at hc
  split at hc
  next => exact hs _ _ (page0.property.symm ▸ hc)
  next => exact hs _ _ (page1.property.symm ▸ hc)
  next => exact hs _ _ (page2.property.symm ▸ hc)
  next => exact hs _ _ (page3.property.symm ▸ hc)
  next => exact hs _ _ (page4.property.symm ▸ hc)
  next => exact hs _ _ (page5.property.symm ▸ hc)
  next => exact hs _ _ (page6.property.symm ▸ hc)
  next => exact hs _ _ (page7.property.symm ▸ hc)
  next => exact hs _ _ (page8.property.symm ▸ hc)
  next => exact hs _ _ (page9.property.symm ▸ hc)
  next => exact hs _ _ (page10.property.symm ▸ hc)
  next => exact hs _ _ (page11.property.symm ▸ hc)
  next => exact hs _ _ (page12.property.symm ▸ hc)
  next => exact hs _ _ (page13.property.symm ▸ hc)
  next => exact hs _ _ (page14.property.symm ▸ hc)
  next => exact hs _ _ (page15.property.symm ▸ hc)
  next => exact hs _ _ (page16.property.symm ▸ hc)
  next => exact hs _ _ (page17.property.symm ▸ hc)
  next => exact hs _ _ (page18.property.symm ▸ hc)
  next => exact hs _ _ (page19.property.symm ▸ hc)
  next => simp at hc

theorem outcome {h : Coloring} (hp : Packet h)
    (hu : UnitsHold h (W40Cases.unitsFor true true))
    (path : ∀ l ∈ cube, denseValue h l.1 = l.2) : Outcome h := by
  apply Classical.byContradiction
  intro hn
  exact W40PageCheck.sound checked (denseValue h) (models hp hn hu path)

end W40Scheduled_n00039
#print axioms W40Scheduled_n00039.checked
#print axioms W40Scheduled_n00039.outcome
