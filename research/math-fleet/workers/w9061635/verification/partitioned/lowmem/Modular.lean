prelude
import ExactCore
import Init.Data.List.Nat.Range
import Residues

namespace ModularSearch

def checks : List (Nat × Nat) := [(157, 126304807362733370595828809000324029340048915995),
  (163, 4897055654650805677578640992142773019711325193811),
  (167, 6058870142380879454330449817022811454536025988063),
  (173, 6959499201072490563778903106400207980707536372360787),
  (179, 213639904063009026037015904849907732195616726489756219),
  (181, 2211898081514375631961044640985059119846564062529976891),
  (191, 26252236807386378396776436556232156846523662924177192831),
  (193, 12141444129520299540464513365627305638510449038044929807327),
  (197, 118293807873742757827437296739134280345237452048103702628051),
  (199, 113609121299519182719251449131805282219309388139817713625015),
  (211, 1276851644109113882183330310376468972669945505335701621656087155),
  (223, 2341578194317687999480691957418079046404556494213344638229394998167),
  (227, 64921184177694085253139702133910157218476815637784532535037175340699),
  (229, 622496887405363581323637999554697472253602734436003095745513373030971),
  (233, 11407298157331152343070632129032946256988158338589093115578919345316759),
  (239, 7065734077645836540429506696338911894775431419613439055992324412120959),
  (241, 3503677951953348316105854456354073289344456812647089274464254465766954879),
  (251, 980841963289099760117707917989875854385982037078632413407484287068694360763),
  (257, 189673887108532091883640599555809057228439300247316657175789612993071949523735),
  (263, 594840964307296816185063038393585183677063853173192926460230716038812197665631),
  (269, 580539669191279374314387280562189650426427849693336474503682780225423163520019059),
  (271, 535085064958530634767033622085250785900246216994172156630855133189881184858361783),
  (277, 169649982235686309130470802228531269774199279225300883921181709875809568356557207195)]

def maskOK (z : Nat × Nat) : Bool :=
  decide (0 < z.1) && (List.range z.1).all fun r => Screen.hit z.2 z.1 (r*r)

set_option maxRecDepth 10000 in
theorem valid : checks.all maskOK = true := by decide +kernel

def check (product : Nat) : Bool :=
  !(checks.all fun z => Screen.hit z.2 z.1 (4*product+1))

theorem check_sound (v : Nat) (h : check v = true) : RecordSearch.nonsquare v = true := by
  change decide ((4*v+1).sqrt^2 ≠ 4*v+1) = true
  apply decide_eq_true
  intro eq
  have positive : (checks.all fun z => Screen.hit z.2 z.1 (4*v+1)) = true := by
    apply List.all_eq_true.mpr
    intro z hz
    have ok := Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid z hz)
    apply Screen.hit_square _ _ _ (of_decide_eq_true ok.1) _ eq
    intro r
    exact List.all_eq_true.mp ok.2 r.val (List.mem_range.mpr r.isLt)
  change (!(checks.all fun z => Screen.hit z.2 z.1 (4*v+1))) = true at h
  rw [positive] at h
  contradiction

def reject (bound : Nat) : List Nat → Nat → Nat → Bool
  | _, 0, acc => (List.range (bound/acc)).all fun i => check (acc*(i+1))
  | [], _+1, _ => true
  | p::ps, k+1, acc =>
    if bound < acc*((p::ps).take (k+1)).prod then true
    else reject bound ps k (acc*p) && reject bound ps (k+1) acc

theorem sound (bound : Nat) (ps : List Nat) (k acc : Nat)
    (h : reject bound ps k acc = true) : RecordSearch.reject bound ps k acc = true := by
  induction ps generalizing k acc with
  | nil =>
    cases k with
    | zero =>
      apply List.all_eq_true.mpr
      intro i hi
      exact check_sound _ (List.all_eq_true.mp h _ hi)
    | succ k => rfl
  | cons p ps ih =>
    cases k with
    | zero =>
      apply List.all_eq_true.mpr
      intro i hi
      exact check_sound _ (List.all_eq_true.mp h _ hi)
    | succ k =>
      simp only [reject, RecordSearch.reject] at h ⊢
      by_cases cut : bound < acc * ((p::ps).take (k+1)).prod
      · simp only [if_pos cut]
      · simp only [if_neg cut] at h ⊢
        have both := Bool.and_eq_true_iff.mp h
        exact Bool.and_eq_true_iff.mpr ⟨ih _ _ both.1, ih _ _ both.2⟩

end ModularSearch
