prelude
import HorizonRowsAssembly
import Prefix72
import LiftedRows

namespace Erdos39.FiniteHorizon123
open Arc123Arithmetic HorizonRowsAssembly

/-- A single finite Sidon set realizes the exact specified quotas
simultaneously in all 124 bands, starting at scale zero. -/
theorem exists_sidon_in_all_bands : Conclusion := by
  obtain ⟨late,rows,high,unique⟩ := LiftedRows.family
  apply splice Prefix72.points late
  · intro j hj
    obtain ⟨hd,hs,loc⟩ := Prefix72.row_spec hj
    exact ⟨hd,hs,fun x hx => ⟨(loc x hx).1,(loc x hx).2.1⟩⟩
  · intro j lo hi
    exact rows j lo hi
  · intro i hi k hk a ha b hb d hd e he hab hde hg
    exact Prefix72.gap_unique hi hk ha hb hd he hab hde hg
  · intro i li hi k lk hk a ha b hb d hd e he hab hde hg
    exact unique i k li hi lk hk a ha b hb d hd e he hab hde hg
  · intro j hj a ha b hb
    exact Prefix72.diameter hj ha hb
  · intro j lo hi a ha b hb hab
    exact high j lo hi a ha b hb hab

end Erdos39.FiniteHorizon123
