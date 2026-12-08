import ExceptionalGraphs00
import ExceptionalGraphs01
import ExceptionalGraphs02
import ExceptionalGraphs03
import ExceptionalGraphs04
import ExceptionalGraphs05
import ExceptionalGraphs06
import ExceptionalGraphs07
import ExceptionalGraphs08
import ExceptionalGraphs09
import ExceptionalGraphs10
import ExceptionalGraphs11
import ExceptionalGraphs12
import ExceptionalGraphs13
import ExceptionalGraphs14
import ExceptionalGraphs15

namespace EricksonExceptionalGraphs
open EricksonSevenFinite OMA.S_opg_exact_colorings_of_graphs

structure Exclusion where
  total : Nat
  target : Nat
  excludes : ¬ P total target

def graphRows : List Exclusion := [
  ⟨39867, 1587, avoid_39867_1587⟩,
  ⟨40857, 1587, avoid_40857_1587⟩,
  ⟨43395, 1587, avoid_43395_1587⟩,
  ⟨43459, 1585, avoid_43459_1585⟩,
  ⟨43460, 1586, avoid_43460_1586⟩,
  ⟨43461, 1587, avoid_43461_1587⟩,
  ⟨45244, 1585, avoid_45244_1585⟩,
  ⟨45245, 1586, avoid_45245_1586⟩,
  ⟨45246, 1587, avoid_45246_1587⟩,
  ⟨45853, 1585, avoid_45853_1585⟩,
  ⟨45854, 1586, avoid_45854_1586⟩,
  ⟨45855, 1587, avoid_45855_1587⟩,
  ⟨45861, 1587, avoid_45861_1587⟩,
  ⟨47065, 1585, avoid_47065_1585⟩,
  ⟨47066, 1586, avoid_47066_1586⟩,
  ⟨47639, 1586, avoid_47639_1586⟩,
  ⟨47640, 1587, avoid_47640_1587⟩,
  ⟨48278, 1586, avoid_48278_1586⟩,
  ⟨49465, 1585, avoid_49465_1585⟩,
  ⟨49466, 1586, avoid_49466_1586⟩,
  ⟨49508, 1586, avoid_49508_1586⟩,
  ⟨49509, 1587, avoid_49509_1587⟩,
  ⟨49538, 1586, avoid_49538_1586⟩,
  ⟨49539, 1587, avoid_49539_1587⟩,
  ⟨50755, 1585, avoid_50755_1585⟩,
  ⟨50756, 1586, avoid_50756_1586⟩,
  ⟨50757, 1587, avoid_50757_1587⟩,
  ⟨51426, 1587, avoid_51426_1587⟩,
  ⟨52015, 1585, avoid_52015_1585⟩,
  ⟨52016, 1586, avoid_52016_1586⟩,
  ⟨52017, 1587, avoid_52017_1587⟩,
  ⟨52069, 1585, avoid_52069_1585⟩,
  ⟨52070, 1586, avoid_52070_1586⟩,
  ⟨53318, 1586, avoid_53318_1586⟩,
  ⟨53329, 1585, avoid_53329_1585⟩,
  ⟨53330, 1586, avoid_53330_1586⟩,
  ⟨54625, 1585, avoid_54625_1585⟩,
  ⟨54626, 1586, avoid_54626_1586⟩,
  ⟨54627, 1587, avoid_54627_1587⟩,
  ⟨54631, 1585, avoid_54631_1585⟩,
  ⟨54632, 1586, avoid_54632_1586⟩,
  ⟨54633, 1587, avoid_54633_1587⟩,
  ⟨54663, 1587, avoid_54663_1587⟩,
  ⟨54675, 1587, avoid_54675_1587⟩,
  ⟨54705, 1587, avoid_54705_1587⟩,
  ⟨55320, 1587, avoid_55320_1587⟩,
  ⟨55971, 1587, avoid_55971_1587⟩,
  ⟨56007, 1587, avoid_56007_1587⟩,
  ⟨56013, 1587, avoid_56013_1587⟩,
  ⟨56043, 1587, avoid_56043_1587⟩,
  ⟨56658, 1587, avoid_56658_1587⟩,
  ⟨56664, 1587, avoid_56664_1587⟩,
  ⟨56706, 1587, avoid_56706_1587⟩,
  ⟨57345, 1587, avoid_57345_1587⟩,
  ⟨57387, 1587, avoid_57387_1587⟩,
  ⟨58038, 1587, avoid_58038_1587⟩,
  ⟨58050, 1587, avoid_58050_1587⟩,
  ⟨58659, 1587, avoid_58659_1587⟩,
  ⟨58665, 1587, avoid_58665_1587⟩,
  ⟨58677, 1587, avoid_58677_1587⟩,
  ⟨58683, 1587, avoid_58683_1587⟩,
  ⟨58713, 1587, avoid_58713_1587⟩,
  ⟨58725, 1587, avoid_58725_1587⟩,
  ⟨58737, 1587, avoid_58737_1587⟩,
  ⟨59346, 1587, avoid_59346_1587⟩,
  ⟨59370, 1587, avoid_59370_1587⟩,
  ⟨59382, 1587, avoid_59382_1587⟩,
  ⟨59406, 1587, avoid_59406_1587⟩,
  ⟨59424, 1587, avoid_59424_1587⟩,
  ⟨60045, 1587, avoid_60045_1587⟩,
  ⟨60081, 1587, avoid_60081_1587⟩,
  ⟨60093, 1587, avoid_60093_1587⟩,
  ⟨60105, 1587, avoid_60105_1587⟩,
  ⟨60732, 1587, avoid_60732_1587⟩,
  ⟨60750, 1587, avoid_60750_1587⟩,
  ⟨60756, 1587, avoid_60756_1587⟩,
  ⟨60810, 1587, avoid_60810_1587⟩,
  ⟨61449, 1587, avoid_61449_1587⟩,
  ⟨61473, 1587, avoid_61473_1587⟩,
  ⟨61485, 1587, avoid_61485_1587⟩,
  ⟨61491, 1587, avoid_61491_1587⟩,
  ⟨61509, 1587, avoid_61509_1587⟩,
  ⟨62166, 1587, avoid_62166_1587⟩,
  ⟨62184, 1587, avoid_62184_1587⟩,
  ⟨62208, 1587, avoid_62208_1587⟩,
  ⟨62841, 1587, avoid_62841_1587⟩,
  ⟨62853, 1587, avoid_62853_1587⟩,
  ⟨62865, 1587, avoid_62865_1587⟩,
  ⟨62901, 1587, avoid_62901_1587⟩,
  ⟨62907, 1587, avoid_62907_1587⟩,
  ⟨62925, 1587, avoid_62925_1587⟩,
  ⟨62931, 1587, avoid_62931_1587⟩,
  ⟨63588, 1587, avoid_63588_1587⟩,
  ⟨63612, 1587, avoid_63612_1587⟩,
  ⟨63624, 1587, avoid_63624_1587⟩,
  ⟨64269, 1587, avoid_64269_1587⟩,
  ⟨64275, 1587, avoid_64275_1587⟩,
  ⟨64305, 1587, avoid_64305_1587⟩,
  ⟨64323, 1587, avoid_64323_1587⟩,
  ⟨64335, 1587, avoid_64335_1587⟩,
  ⟨64986, 1587, avoid_64986_1587⟩,
  ⟨65016, 1587, avoid_65016_1587⟩,
  ⟨65046, 1587, avoid_65046_1587⟩,
  ⟨65070, 1587, avoid_65070_1587⟩,
  ⟨65715, 1587, avoid_65715_1587⟩,
  ⟨65721, 1587, avoid_65721_1587⟩,
  ⟨65733, 1587, avoid_65733_1587⟩,
  ⟨65763, 1587, avoid_65763_1587⟩,
  ⟨65769, 1587, avoid_65769_1587⟩,
  ⟨65781, 1587, avoid_65781_1587⟩,
  ⟨65793, 1587, avoid_65793_1587⟩,
  ⟨66450, 1587, avoid_66450_1587⟩,
  ⟨67173, 1587, avoid_67173_1587⟩,
  ⟨67179, 1587, avoid_67179_1587⟩,
  ⟨67185, 1587, avoid_67185_1587⟩,
  ⟨67902, 1587, avoid_67902_1587⟩]

def graphPairs : List (Nat × Nat) :=
  graphRows.map (fun r => (r.total, r.target))

theorem graph_exclusions {c m : Nat} (h : (c,m) ∈ graphPairs) : ¬ P c m := by
  change (c,m) ∈ graphRows.map (fun r => (r.total, r.target)) at h
  obtain ⟨r, _, e⟩ := List.mem_map.mp h
  have hc : r.total = c := congrArg Prod.fst e
  have hm : r.target = m := congrArg Prod.snd e
  simpa only [← hc, ← hm] using r.excludes

end EricksonExceptionalGraphs
