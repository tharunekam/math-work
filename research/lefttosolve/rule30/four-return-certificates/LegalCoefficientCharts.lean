prelude
import LegalCoefficientFreedom
import FaithfulControl

namespace Rule30MaskCount

open Rule30Control (Support Input Observation legal law normal value valueList readANF readLow readDiff
  Local basisExpansion expansion_value pack unpack action tail prepend)
local infixl:65 " ⊻ " => Bool.xor

private theorem expansion_of_read : ∀ (w : Nat) (f g : Observation),
    (∀ m : Support, m.length=w → readANF m f=readANF m g) →
    basisExpansion w f=basisExpansion w g
  | 0,f,g,h => by
    have ee : f (fun _ => false)=g (fun _ => false) := h [] rfl
    simp [basisExpansion,ee]
  | w+1,f,g,h => by
    have hl := expansion_of_read w (readLow f) (readLow g)
      (fun m hm => h (false::m) (congrArg (·+1) hm))
    have hr := expansion_of_read w (readDiff f) (readDiff g)
      (fun m hm => h (true::m) (congrArg (·+1) hm))
    simp only [basisExpansion,hl,hr]

theorem local_functions_equal_by_coefficients (w : Nat) (f g : Observation)
    (hf : Local w f) (hg : Local w g)
    (h : ∀ m : Support, m.length=w → readANF m f=readANF m g) : f=g := by
  funext x
  rw [←expansion_value w f hf x,←expansion_value w g hg x,expansion_of_read w f g h]

private theorem illegal_reads_false (w : Nat) (s : Support) (hs : s.length=w) (hn : ¬legal s) :
    ∀ ms, law w ms → readANF s (valueList ms)=false
  | [],_ => Rule30Control.read_zero _
  | m::ms,h => by
    have hm := h m (.head _)
    have ne : s≠m := fun he => hn (he ▸ hm.2)
    change readANF s (fun x => value m x ⊻ valueList ms x)=_
    rw [Rule30Control.read_add,Rule30Control.read_monomial _ _ (hs.trans hm.1.symm),
      illegal_reads_false w s hs hn ms (fun t ht => h t (.tail _ ht))]
    simp [ne]

theorem selected_represents_every_polynomial (w : Nat) (ms : List Support) (hm : law w ms) :
    valueList (selected w (fun m => readANF m (valueList ms))) = valueList ms := by
  apply local_functions_equal_by_coefficients w _ _
    (Rule30Control.list_local w _ (selected_law w _)) (Rule30Control.list_local w ms hm)
  intro s hs
  by_cases hl : legal s
  · exact read_selected w _ s hs hl
  · rw [illegal_reads_false w s hs hl _ (selected_law w _),illegal_reads_false w s hs hl ms hm]

abbrev Chart := Nat → Support → Bool

def chartMap (c : Chart) : Nat → Input → Input
  | 0 => id
  | w+1 => fun x => prepend (x 0 ⊻ valueList (selected w (c w)) (tail x)) (chartMap c w (tail x))

theorem chart_normal (c : Chart) : ∀ w, normal w (chartMap c w)
  | 0 => rfl
  | w+1 => ⟨chartMap c w,selected w (c w),chart_normal c w,selected_law w _,rfl⟩

theorem chart_complete : ∀ w (f : Input → Input), normal w f → ∃ c, chartMap c w=f
  | 0,f,h => ⟨fun _ _ => false,h.symm⟩
  | w+1,f,h => by
    obtain ⟨g,ms,hn,hl,rfl⟩ := h
    obtain ⟨c,hc⟩ := chart_complete w g hn
    let d : Chart := fun i m => if i=w then readANF m (valueList ms) else c i m
    have lower : ∀ n, n≤w → chartMap d n=chartMap c n := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        have eq : d n=c n := by funext m; simp [d,show n≠w by omega]
        funext x
        change prepend (x 0 ⊻ valueList (selected n (d n)) (tail x)) (chartMap d n (tail x)) = _
        rw [eq,ih (by omega)]
        rfl
    refine ⟨d,?_⟩
    have here : d w=fun m => readANF m (valueList ms) := by funext m; simp [d]
    funext x
    change prepend (x 0 ⊻ valueList (selected w (d w)) (tail x)) (chartMap d w (tail x)) = _
    rw [here,selected_represents_every_polynomial w ms hl,lower w (by omega),hc]

theorem chart_unique : ∀ w (c d : Chart), chartMap c w=chartMap d w ↔
    ∀ i, i<w → ∀ s : Support, s.length=i → legal s → c i s=d i s
  | 0,_,_ => ⟨fun _ _ h => by omega,fun _ => rfl⟩
  | w+1,c,d => by
    constructor
    · intro h
      have left : chartMap c w=chartMap d w := by
        funext x
        exact congrArg tail (congrFun h (prepend false x))
      have right : valueList (selected w (c w))=valueList (selected w (d w)) := by
        funext x
        have eq := congrArg (fun z : Input => z 0) (congrFun h (prepend false x))
        change false ⊻ valueList (selected w (c w)) x=false ⊻ valueList (selected w (d w)) x at eq
        simpa using eq
      intro i hi s hs hl
      by_cases he : i=w
      · cases he; exact (independent_legal_coefficients _ _ _).mp right s hs hl
      · exact (chart_unique w c d).mp left i (by omega) s hs hl
    · intro h
      have left := (chart_unique w c d).mpr (fun i hi => h i (by omega))
      have right := (independent_legal_coefficients w (c w) (d w)).mpr (h w (by omega))
      funext x
      change prepend (x 0 ⊻ valueList (selected w (c w)) (tail x)) (chartMap c w (tail x)) = _
      rw [right,left]
      rfl

theorem physical_charts_equal (w : Nat) (c d : Chart) :
    action w (chartMap c w)=action w (chartMap d w) ↔
    ∀ i, i<w → ∀ s : Support, s.length=i → legal s → c i s=d i s := by
  constructor
  · intro h
    exact (chart_unique w c d).mp (Rule30Control.action_faithful w _ _ (chart_normal c w) (chart_normal d w) h)
  · intro h
    rw [(chart_unique w c d).mpr h]

#print axioms local_functions_equal_by_coefficients
#print axioms selected_represents_every_polynomial
#print axioms chart_complete
#print axioms physical_charts_equal

end Rule30MaskCount
