import Init.Data.Nat.Sqrt.Basic
import Init.Data.List.Basic

namespace Erdos41.FixedRankIncrementLedger

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure Cost where
  integral : Nat
  half : Nat
  quarter : Nat
  tenth : Nat
  deriving DecidableEq, Repr

def Cost.add (a b : Cost) : Cost :=
  ⟨a.integral + b.integral, a.half + b.half,
   a.quarter + b.quarter, a.tenth + b.tenth⟩

def scale : Nat := 1000000000
def mesh : Nat := 2048

def coordinates (i : Nat) : Nat × Nat :=
  let u := mesh * mesh + i * i
  (u * u, 4 * i * i * mesh * mesh)

def excess (u v l w tn td k p q : Nat) : Nat :=
  let a := u ^ 3
  let b := k * (a - v ^ 3)
  if td * l < tn * w ∨ b ≤ a then 0 else
    let c₁ := Nat.sqrt (scale ^ 2 * p ^ 2 * b / (q ^ 2 * a))
    let c₂ := Nat.sqrt (scale ^ 2 * (q-p) ^ 3 * b / (q ^ 2 * (q*b-p*a)))
    c₁ + c₂ - scale

def atPoint (i : Nat) : Cost :=
  let (u,v) := coordinates i
  let (w,l) := coordinates (i-1)
  let f := Nat.sqrt (scale ^ 2 * 16 * mesh ^ 4 * (u+v) /
    (u*u+v*u+v*v))
  ⟨f, f*excess u v l w 1 2 20 315 1000,
    f*excess u v l w 3 4 100 229 1000,
    f*excess u v l w 9 10 1000 154 1000⟩

def block : Nat → Nat → Cost
  | 0, i => atPoint i
  | n+1, i => (block n i).add (block n (i+2^n))

private theorem part_5_1 : block 5 1 = ⟨127989078438, 0, 0, 0⟩ := by decide +kernel

private theorem part_5_33 : block 5 33 = ⟨127925272156, 0, 0, 0⟩ := by decide +kernel

private theorem part_5_65 : block 5 65 = ⟨127797368443, 0, 0, 0⟩ := by decide +kernel

private theorem part_5_97 : block 5 97 = ⟨127602942132, 0, 0, 0⟩ := by decide +kernel

private theorem part_5_129 : block 5 129 = ⟨127338591672, 0, 0, 0⟩ := by decide +kernel

private theorem part_5_161 : block 5 161 = ⟨127000191249, 0, 0, 0⟩ := by decide +kernel

private theorem part_5_193 : block 5 193 = ⟨126583197581, 0, 0, 0⟩ := by decide +kernel

private theorem part_5_225 : block 5 225 = ⟨126082989490, 0, 0, 0⟩ := by decide +kernel

private theorem part_5_257 : block 5 257 = ⟨125495216265, 0, 0, 0⟩ := by decide +kernel

private theorem part_5_289 : block 5 289 = ⟨124816130776, 0, 0, 0⟩ := by decide +kernel

private theorem part_5_321 : block 5 321 = ⟨124042885004, 0, 0, 0⟩ := by decide +kernel

private theorem part_5_353 : block 5 353 = ⟨123173769574, 0, 0, 0⟩ := by decide +kernel

private theorem part_5_385 : block 5 385 = ⟨122208383874, 0, 0, 0⟩ := by decide +kernel

private theorem part_5_417 : block 5 417 = ⟨121147729501, 0, 0, 0⟩ := by decide +kernel

private theorem part_5_449 : block 5 449 = ⟨119994226222, 0, 0, 0⟩ := by decide +kernel

private theorem part_5_481 : block 5 481 = ⟨118751655390, 0, 0, 0⟩ := by decide +kernel

private theorem part_5_513 : block 5 513 = ⟨117425040748, 0, 0, 0⟩ := by decide +kernel

private theorem part_5_545 : block 5 545 = ⟨116020480129, 0, 0, 0⟩ := by decide +kernel

private theorem part_5_577 : block 5 577 = ⟨114544943194, 0, 0, 0⟩ := by decide +kernel

private theorem part_5_609 : block 5 609 = ⟨113006050913, 0, 0, 0⟩ := by decide +kernel

private theorem part_5_641 : block 5 641 = ⟨111411851119, 0, 0, 0⟩ := by decide +kernel

private theorem part_5_673 : block 5 673 = ⟨109770602600, 0, 0, 0⟩ := by decide +kernel

private theorem part_5_705 : block 5 705 = ⟨108090577369, 0, 0, 0⟩ := by decide +kernel

private theorem part_5_737 : block 5 737 = ⟨106379887783, 0, 0, 0⟩ := by decide +kernel

private theorem part_5_769 : block 5 769 = ⟨104646342464, 0, 0, 0⟩ := by decide +kernel

private theorem part_5_801 : block 5 801 = ⟨102897332383, 0, 0, 0⟩ := by decide +kernel

private theorem part_5_833 : block 5 833 = ⟨101139746499, 41797389531322119669, 0, 0⟩ := by decide +kernel

private theorem part_5_865 : block 5 865 = ⟨99379914786, 86854089286687672318, 0, 0⟩ := by decide +kernel

private theorem part_5_897 : block 5 897 = ⟨97623575652, 83622018631540976804, 0, 0⟩ := by decide +kernel

private theorem part_5_929 : block 5 929 = ⟨95875864041, 80300313341527822290, 0, 0⟩ := by decide +kernel

private theorem part_5_961 : block 5 961 = ⟨94141316430, 76900300849445474606, 0, 0⟩ := by decide +kernel

private theorem part_5_993 : block 5 993 = ⟨92423889104, 73433662668178130431, 0, 0⟩ := by decide +kernel

private theorem part_5_1025 : block 5 1025 = ⟨90726986273, 69912294506344365793, 0, 0⟩ := by decide +kernel

private theorem part_5_1057 : block 5 1057 = ⟨89053495016, 66348176097608844394, 0, 0⟩ := by decide +kernel

private theorem part_5_1089 : block 5 1089 = ⟨87405824612, 62753253115024760348, 0, 0⟩ := by decide +kernel

private theorem part_5_1121 : block 5 1121 = ⟨85785948088, 59139332893971364417, 0, 0⟩ := by decide +kernel

private theorem part_5_1153 : block 5 1153 = ⟨84195444355, 55517995628640594238, 3694509466071783408, 0⟩ := by decide +kernel

private theorem part_5_1185 : block 5 1185 = ⟨82635539779, 51900522171092538812, 114868284176227813122, 0⟩ := by decide +kernel

private theorem part_5_1217 : block 5 1217 = ⟨81107148079, 48297839865586284841, 108382397067644178205, 0⟩ := by decide +kernel

private theorem part_5_1249 : block 5 1249 = ⟨79610908110, 44720487730060952924, 101942350715036284500, 0⟩ := by decide +kernel

private theorem part_5_1281 : block 5 1281 = ⟨78147219001, 41178602848285711891, 95563482782022931426, 0⟩ := by decide +kernel

private theorem part_5_1313 : block 5 1313 = ⟨76716272472, 37681930800092444740, 89260099582478969463, 0⟩ := by decide +kernel

private theorem part_5_1345 : block 5 1345 = ⟨75318082269, 34239864443993986825, 83045452551121176351, 0⟩ := by decide +kernel

private theorem part_5_1377 : block 5 1377 = ⟨73952510672, 30861517613804366980, 76931733306003736030, 0⟩ := by decide +kernel

private theorem part_5_1409 : block 5 1409 = ⟨72619292236, 27555844460569599419, 70930086797503606120, 0⟩ := by decide +kernel

private theorem part_5_1441 : block 5 1441 = ⟨71318054866, 24331821699696454902, 65050643448424583708, 0⟩ := by decide +kernel

private theorem part_5_1473 : block 5 1473 = ⟨70048338426, 21198722146871366259, 59302571690312383688, 132689352816926894408⟩ := by decide +kernel

private theorem part_5_1505 : block 5 1505 = ⟨68809611097, 18166526922300985702, 53694154697295642507, 145707883709200346382⟩ := by decide +kernel

private theorem part_5_1537 : block 5 1537 = ⟨67601283602, 15246558309612070079, 48232898159443667281, 133476621843196578334⟩ := by decide +kernel

private theorem part_5_1569 : block 5 1569 = ⟨66422721605, 12452479886155151605, 42925681520751297767, 121574392551109807544⟩ := by decide +kernel

private theorem part_5_1601 : block 5 1601 = ⟨65273256394, 9801937268996920288, 37778975304995211006, 110010773552161559154⟩ := by decide +kernel

private theorem part_5_1633 : block 5 1633 = ⟨64152194094, 7319377248891143232, 32799165567147883877, 98793490730966337543⟩ := by decide +kernel

private theorem part_5_1665 : block 5 1665 = ⟨63058823494, 5041172957359028056, 27993063191028707733, 87928564709712972638⟩ := by decide +kernel

private theorem part_5_1697 : block 5 1697 = ⟨61992422780, 3025618531905741808, 23368750264798534143, 77420483077543705932⟩ := by decide +kernel

private theorem part_5_1729 : block 5 1729 = ⟨60952265146, 1374250971431736115, 18937079920031752066, 67272416527048531068⟩ := by decide +kernel

private theorem part_5_1761 : block 5 1761 = ⟨59937623577, 283169354623402844, 14714533050267170963, 57486520325685843292⟩ := by decide +kernel

private theorem part_5_1793 : block 5 1793 = ⟨58947774821, 497054761532783, 10729137101154443494, 48064417997707066858⟩ := by decide +kernel

private theorem part_5_1825 : block 5 1825 = ⟨57982002645, 0, 7034073233331558825, 39008113621554533972⟩ := by decide +kernel

private theorem part_5_1857 : block 5 1857 = ⟨57039600564, 0, 3743567079245165226, 30322031268590693266⟩ := by decide +kernel

private theorem part_5_1889 : block 5 1889 = ⟨56119874012, 0, 1148390417802289817, 22018487971148546467⟩ := by decide +kernel

private theorem part_5_1921 : block 5 1921 = ⟨55222142085, 0, 33011911128957777, 14136060973553418449⟩ := by decide +kernel

private theorem part_5_1953 : block 5 1953 = ⟨54345738927, 0, 0, 6825579257963842771⟩ := by decide +kernel

private theorem part_5_1985 : block 5 1985 = ⟨53490014768, 0, 0, 1126052052596961450⟩ := by decide +kernel

private theorem part_5_2017 : block 5 2017 = ⟨52654336710, 0, 0, 0⟩ := by decide +kernel

private theorem part_6_1 : block 6 1 = ⟨255914350594, 0, 0, 0⟩ := by
  change (block 5 1).add (block 5 33) = _
  rw [part_5_1, part_5_33]

private theorem part_6_65 : block 6 65 = ⟨255400310575, 0, 0, 0⟩ := by
  change (block 5 65).add (block 5 97) = _
  rw [part_5_65, part_5_97]

private theorem part_6_129 : block 6 129 = ⟨254338782921, 0, 0, 0⟩ := by
  change (block 5 129).add (block 5 161) = _
  rw [part_5_129, part_5_161]

private theorem part_6_193 : block 6 193 = ⟨252666187071, 0, 0, 0⟩ := by
  change (block 5 193).add (block 5 225) = _
  rw [part_5_193, part_5_225]

private theorem part_6_257 : block 6 257 = ⟨250311347041, 0, 0, 0⟩ := by
  change (block 5 257).add (block 5 289) = _
  rw [part_5_257, part_5_289]

private theorem part_6_321 : block 6 321 = ⟨247216654578, 0, 0, 0⟩ := by
  change (block 5 321).add (block 5 353) = _
  rw [part_5_321, part_5_353]

private theorem part_6_385 : block 6 385 = ⟨243356113375, 0, 0, 0⟩ := by
  change (block 5 385).add (block 5 417) = _
  rw [part_5_385, part_5_417]

private theorem part_6_449 : block 6 449 = ⟨238745881612, 0, 0, 0⟩ := by
  change (block 5 449).add (block 5 481) = _
  rw [part_5_449, part_5_481]

private theorem part_6_513 : block 6 513 = ⟨233445520877, 0, 0, 0⟩ := by
  change (block 5 513).add (block 5 545) = _
  rw [part_5_513, part_5_545]

private theorem part_6_577 : block 6 577 = ⟨227550994107, 0, 0, 0⟩ := by
  change (block 5 577).add (block 5 609) = _
  rw [part_5_577, part_5_609]

private theorem part_6_641 : block 6 641 = ⟨221182453719, 0, 0, 0⟩ := by
  change (block 5 641).add (block 5 673) = _
  rw [part_5_641, part_5_673]

private theorem part_6_705 : block 6 705 = ⟨214470465152, 0, 0, 0⟩ := by
  change (block 5 705).add (block 5 737) = _
  rw [part_5_705, part_5_737]

private theorem part_6_769 : block 6 769 = ⟨207543674847, 0, 0, 0⟩ := by
  change (block 5 769).add (block 5 801) = _
  rw [part_5_769, part_5_801]

private theorem part_6_833 : block 6 833 = ⟨200519661285, 128651478818009791987, 0, 0⟩ := by
  change (block 5 833).add (block 5 865) = _
  rw [part_5_833, part_5_865]

private theorem part_6_897 : block 6 897 = ⟨193499439693, 163922331973068799094, 0, 0⟩ := by
  change (block 5 897).add (block 5 929) = _
  rw [part_5_897, part_5_929]

private theorem part_6_961 : block 6 961 = ⟨186565205534, 150333963517623605037, 0, 0⟩ := by
  change (block 5 961).add (block 5 993) = _
  rw [part_5_961, part_5_993]

private theorem part_6_1025 : block 6 1025 = ⟨179780481289, 136260470603953210187, 0, 0⟩ := by
  change (block 5 1025).add (block 5 1057) = _
  rw [part_5_1025, part_5_1057]

private theorem part_6_1089 : block 6 1089 = ⟨173191772700, 121892586008996124765, 0, 0⟩ := by
  change (block 5 1089).add (block 5 1121) = _
  rw [part_5_1089, part_5_1121]

private theorem part_6_1153 : block 6 1153 = ⟨166830984134, 107418517799733133050, 118562793642299596530, 0⟩ := by
  change (block 5 1153).add (block 5 1185) = _
  rw [part_5_1153, part_5_1185]

private theorem part_6_1217 : block 6 1217 = ⟨160718056189, 93018327595647237765, 210324747782680462705, 0⟩ := by
  change (block 5 1217).add (block 5 1249) = _
  rw [part_5_1217, part_5_1249]

private theorem part_6_1281 : block 6 1281 = ⟨154863491473, 78860533648378156631, 184823582364501900889, 0⟩ := by
  change (block 5 1281).add (block 5 1313) = _
  rw [part_5_1281, part_5_1313]

private theorem part_6_1345 : block 6 1345 = ⟨149270592941, 65101382057798353805, 159977185857124912381, 0⟩ := by
  change (block 5 1345).add (block 5 1377) = _
  rw [part_5_1345, part_5_1377]

private theorem part_6_1409 : block 6 1409 = ⟨143937347102, 51887666160266054321, 135980730245928189828, 0⟩ := by
  change (block 5 1409).add (block 5 1441) = _
  rw [part_5_1409, part_5_1441]

private theorem part_6_1473 : block 6 1473 = ⟨138857949523, 39365249069172351961, 112996726387608026195, 278397236526127240790⟩ := by
  change (block 5 1473).add (block 5 1505) = _
  rw [part_5_1473, part_5_1505]

private theorem part_6_1537 : block 6 1537 = ⟨134024005207, 27699038195767221684, 91158579680194965048, 255051014394306385878⟩ := by
  change (block 5 1537).add (block 5 1569) = _
  rw [part_5_1537, part_5_1569]

private theorem part_6_1601 : block 6 1601 = ⟨129425450488, 17121314517888063520, 70578140872143094883, 208804264283127896697⟩ := by
  change (block 5 1601).add (block 5 1633) = _
  rw [part_5_1601, part_5_1633]

private theorem part_6_1665 : block 6 1665 = ⟨125051246274, 8066791489264769864, 51361813455827241876, 165349047787256678570⟩ := by
  change (block 5 1665).add (block 5 1697) = _
  rw [part_5_1665, part_5_1697]

private theorem part_6_1729 : block 6 1729 = ⟨120889888723, 1657420326055138959, 33651612970298923029, 124758936852734374360⟩ := by
  change (block 5 1729).add (block 5 1761) = _
  rw [part_5_1729, part_5_1761]

private theorem part_6_1793 : block 6 1793 = ⟨116929777466, 497054761532783, 17763210334486002319, 87072531619261600830⟩ := by
  change (block 5 1793).add (block 5 1825) = _
  rw [part_5_1793, part_5_1825]

private theorem part_6_1857 : block 6 1857 = ⟨113159474576, 0, 4891957497047455043, 52340519239739239733⟩ := by
  change (block 5 1857).add (block 5 1889) = _
  rw [part_5_1857, part_5_1889]

private theorem part_6_1921 : block 6 1921 = ⟨109567881012, 0, 33011911128957777, 20961640231517261220⟩ := by
  change (block 5 1921).add (block 5 1953) = _
  rw [part_5_1921, part_5_1953]

private theorem part_6_1985 : block 6 1985 = ⟨106144351478, 0, 0, 1126052052596961450⟩ := by
  change (block 5 1985).add (block 5 2017) = _
  rw [part_5_1985, part_5_2017]

private theorem part_7_1 : block 7 1 = ⟨511314661169, 0, 0, 0⟩ := by
  change (block 6 1).add (block 6 65) = _
  rw [part_6_1, part_6_65]

private theorem part_7_129 : block 7 129 = ⟨507004969992, 0, 0, 0⟩ := by
  change (block 6 129).add (block 6 193) = _
  rw [part_6_129, part_6_193]

private theorem part_7_257 : block 7 257 = ⟨497528001619, 0, 0, 0⟩ := by
  change (block 6 257).add (block 6 321) = _
  rw [part_6_257, part_6_321]

private theorem part_7_385 : block 7 385 = ⟨482101994987, 0, 0, 0⟩ := by
  change (block 6 385).add (block 6 449) = _
  rw [part_6_385, part_6_449]

private theorem part_7_513 : block 7 513 = ⟨460996514984, 0, 0, 0⟩ := by
  change (block 6 513).add (block 6 577) = _
  rw [part_6_513, part_6_577]

private theorem part_7_641 : block 7 641 = ⟨435652918871, 0, 0, 0⟩ := by
  change (block 6 641).add (block 6 705) = _
  rw [part_6_641, part_6_705]

private theorem part_7_769 : block 7 769 = ⟨408063336132, 128651478818009791987, 0, 0⟩ := by
  change (block 6 769).add (block 6 833) = _
  rw [part_6_769, part_6_833]

private theorem part_7_897 : block 7 897 = ⟨380064645227, 314256295490692404131, 0, 0⟩ := by
  change (block 6 897).add (block 6 961) = _
  rw [part_6_897, part_6_961]

private theorem part_7_1025 : block 7 1025 = ⟨352972253989, 258153056612949334952, 0, 0⟩ := by
  change (block 6 1025).add (block 6 1089) = _
  rw [part_6_1025, part_6_1089]

private theorem part_7_1153 : block 7 1153 = ⟨327549040323, 200436845395380370815, 328887541424980059235, 0⟩ := by
  change (block 6 1153).add (block 6 1217) = _
  rw [part_6_1153, part_6_1217]

private theorem part_7_1281 : block 7 1281 = ⟨304134084414, 143961915706176510436, 344800768221626813270, 0⟩ := by
  change (block 6 1281).add (block 6 1345) = _
  rw [part_6_1281, part_6_1345]

private theorem part_7_1409 : block 7 1409 = ⟨282795296625, 91252915229438406282, 248977456633536216023, 278397236526127240790⟩ := by
  change (block 6 1409).add (block 6 1473) = _
  rw [part_6_1409, part_6_1473]

private theorem part_7_1537 : block 7 1537 = ⟨263449455695, 44820352713655285204, 161736720552338059931, 463855278677434282575⟩ := by
  change (block 6 1537).add (block 6 1601) = _
  rw [part_6_1537, part_6_1601]

private theorem part_7_1665 : block 7 1665 = ⟨245941134997, 9724211815319908823, 85013426426126164905, 290107984639991052930⟩ := by
  change (block 6 1665).add (block 6 1729) = _
  rw [part_6_1665, part_6_1729]

private theorem part_7_1793 : block 7 1793 = ⟨230089252042, 497054761532783, 22655167831533457362, 139413050859000840563⟩ := by
  change (block 6 1793).add (block 6 1857) = _
  rw [part_6_1793, part_6_1857]

private theorem part_7_1921 : block 7 1921 = ⟨215712232490, 0, 33011911128957777, 22087692284114222670⟩ := by
  change (block 6 1921).add (block 6 1985) = _
  rw [part_6_1921, part_6_1985]

private theorem part_8_1 : block 8 1 = ⟨1018319631161, 0, 0, 0⟩ := by
  change (block 7 1).add (block 7 129) = _
  rw [part_7_1, part_7_129]

private theorem part_8_257 : block 8 257 = ⟨979629996606, 0, 0, 0⟩ := by
  change (block 7 257).add (block 7 385) = _
  rw [part_7_257, part_7_385]

private theorem part_8_513 : block 8 513 = ⟨896649433855, 0, 0, 0⟩ := by
  change (block 7 513).add (block 7 641) = _
  rw [part_7_513, part_7_641]

private theorem part_8_769 : block 8 769 = ⟨788127981359, 442907774308702196118, 0, 0⟩ := by
  change (block 7 769).add (block 7 897) = _
  rw [part_7_769, part_7_897]

private theorem part_8_1025 : block 8 1025 = ⟨680521294312, 458589902008329705767, 328887541424980059235, 0⟩ := by
  change (block 7 1025).add (block 7 1153) = _
  rw [part_7_1025, part_7_1153]

private theorem part_8_1281 : block 8 1281 = ⟨586929381039, 235214830935614916718, 593778224855163029293, 278397236526127240790⟩ := by
  change (block 7 1281).add (block 7 1409) = _
  rw [part_7_1281, part_7_1409]

private theorem part_8_1537 : block 8 1537 = ⟨509390590692, 54544564528975194027, 246750146978464224836, 753963263317425335505⟩ := by
  change (block 7 1537).add (block 7 1665) = _
  rw [part_7_1537, part_7_1665]

private theorem part_8_1793 : block 8 1793 = ⟨445801484532, 497054761532783, 22688179742662415139, 161500743143115063233⟩ := by
  change (block 7 1793).add (block 7 1921) = _
  rw [part_7_1793, part_7_1921]

private theorem part_9_1 : block 9 1 = ⟨1997949627767, 0, 0, 0⟩ := by
  change (block 8 1).add (block 8 257) = _
  rw [part_8_1, part_8_257]

private theorem part_9_513 : block 9 513 = ⟨1684777415214, 442907774308702196118, 0, 0⟩ := by
  change (block 8 513).add (block 8 769) = _
  rw [part_8_513, part_8_769]

private theorem part_9_1025 : block 9 1025 = ⟨1267450675351, 693804732943944622485, 922665766280143088528, 278397236526127240790⟩ := by
  change (block 8 1025).add (block 8 1281) = _
  rw [part_8_1025, part_8_1281]

private theorem part_9_1537 : block 9 1537 = ⟨955192075224, 54545061583736726810, 269438326721126639975, 915464006460540398738⟩ := by
  change (block 8 1537).add (block 8 1793) = _
  rw [part_8_1537, part_8_1793]

private theorem part_10_1 : block 10 1 = ⟨3682727042981, 442907774308702196118, 0, 0⟩ := by
  change (block 9 1).add (block 9 513) = _
  rw [part_9_1, part_9_513]

private theorem part_10_1025 : block 10 1025 = ⟨2222642750575, 748349794527681349295, 1192104093001269728503, 1193861242986667639528⟩ := by
  change (block 9 1025).add (block 9 1537) = _
  rw [part_9_1025, part_9_1537]

theorem totals : block 11 1 = ⟨5905369793556, 1191257568836383545413, 1192104093001269728503, 1193861242986667639528⟩ := by
  change (block 10 1).add (block 10 1025) = _
  rw [part_10_1, part_10_1025]

def passes (a : Cost) : Prop :=
  let threshold := (346411 * mesh * scale - 100000 * a.integral) * scale
  threshold < 100000*a.half ∧ threshold < 100000*a.quarter ∧ threshold < 100000*a.tenth

theorem all_three : passes (block 11 1) := by
  rw [totals]
  unfold passes
  decide +kernel

theorem radical_upper : 12 * 100000 ^ 2 < 346411 ^ 2 := by decide

end Erdos41.FixedRankIncrementLedger

#print axioms Erdos41.FixedRankIncrementLedger.totals
#print axioms Erdos41.FixedRankIncrementLedger.all_three
#print axioms Erdos41.FixedRankIncrementLedger.radical_upper
