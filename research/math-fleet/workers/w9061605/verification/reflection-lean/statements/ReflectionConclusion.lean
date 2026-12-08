import ReflectionRoot00
import ReflectionRoot01
import ReflectionRoot02
import ReflectionRoot03
import ReflectionRoot04
import ReflectionRoot05
import ReflectionRoot06
import ReflectionRoot07
import ReflectionRoot08
import ReflectionRoot09
import ReflectionRoot10
import ReflectionRoot11
import ReflectionRoot12
import ReflectionRoot13
import ReflectionRoot14
import ReflectionRoot15
import ReflectionRoot16
import ReflectionRoot17
import ReflectionRoot18
import ReflectionRoot19
import ReflectionRoot20
import ReflectionRoot21
import ReflectionRoot22
import ReflectionRoot23
import ReflectionRoot24
import ReflectionRoot25
import ReflectionRoot26
import ReflectionRoot27
import ReflectionRoot28
import ReflectionRoot29
import ReflectionRoot30
import ReflectionRoot31
import ReflectionRoot32
import ReflectionRoot33
import ReflectionRoot34
import ReflectionRoot35
import ReflectionRoot36
import ReflectionRoot37
import ReflectionRoot38
import ReflectionRoot39
import ReflectionRoot40
import ReflectionRoot41
import ReflectionRoot42
import ReflectionRoot43
import ReflectionRoot44
import ReflectionRoot45
import ReflectionRoot46
import ReflectionRoot47
import ReflectionRoot48
import ReflectionRoot49
import ReflectionRoot50
import ReflectionRoot51
import ReflectionRoot52
import ReflectionRoot53
import ReflectionRoot54
import ReflectionRoot55
import ReflectionRoot56
import ReflectionRoot57
import ReflectionRoot58
import ReflectionRoot59
import ReflectionRoot60
import ReflectionRoot61
import ReflectionRoot62
import ReflectionRoot63
import ReflectionDomain
set_option maxRecDepth 100000
namespace W9061605Reflection
open scoped BigOperators
theorem all_cells (k : Fin 64) : W9061605Half.Good (rootCell k) := by
  fin_cases k
  · exact W9061605Half.ReflectionRoot00.sparse
  · exact W9061605Half.ReflectionRoot01.sparse
  · exact W9061605Half.ReflectionRoot02.sparse
  · exact W9061605Half.ReflectionRoot03.sparse
  · exact W9061605Half.ReflectionRoot04.sparse
  · exact W9061605Half.ReflectionRoot05.sparse
  · exact W9061605Half.ReflectionRoot06.sparse
  · exact W9061605Half.ReflectionRoot07.sparse
  · exact W9061605Half.ReflectionRoot08.sparse
  · exact W9061605Half.ReflectionRoot09.sparse
  · exact W9061605Half.ReflectionRoot10.sparse
  · exact W9061605Half.ReflectionRoot11.sparse
  · exact W9061605Half.ReflectionRoot12.sparse
  · exact W9061605Half.ReflectionRoot13.sparse
  · exact W9061605Half.ReflectionRoot14.sparse
  · exact W9061605Half.ReflectionRoot15.sparse
  · exact W9061605Half.ReflectionRoot16.sparse
  · exact W9061605Half.ReflectionRoot17.sparse
  · exact W9061605Half.ReflectionRoot18.sparse
  · exact W9061605Half.ReflectionRoot19.sparse
  · exact W9061605Half.ReflectionRoot20.sparse
  · exact W9061605Half.ReflectionRoot21.sparse
  · exact W9061605Half.ReflectionRoot22.sparse
  · exact W9061605Half.ReflectionRoot23.sparse
  · exact W9061605Half.ReflectionRoot24.sparse
  · exact W9061605Half.ReflectionRoot25.sparse
  · exact W9061605Half.ReflectionRoot26.sparse
  · exact W9061605Half.ReflectionRoot27.sparse
  · exact W9061605Half.ReflectionRoot28.sparse
  · exact W9061605Half.ReflectionRoot29.sparse
  · exact W9061605Half.ReflectionRoot30.sparse
  · exact W9061605Half.ReflectionRoot31.sparse
  · exact W9061605Half.ReflectionRoot32.sparse
  · exact W9061605Half.ReflectionRoot33.sparse
  · exact W9061605Half.ReflectionRoot34.sparse
  · exact W9061605Half.ReflectionRoot35.sparse
  · exact W9061605Half.ReflectionRoot36.sparse
  · exact W9061605Half.ReflectionRoot37.sparse
  · exact W9061605Half.ReflectionRoot38.sparse
  · exact W9061605Half.ReflectionRoot39.sparse
  · exact W9061605Half.ReflectionRoot40.sparse
  · exact W9061605Half.ReflectionRoot41.sparse
  · exact W9061605Half.ReflectionRoot42.sparse
  · exact W9061605Half.ReflectionRoot43.sparse
  · exact W9061605Half.ReflectionRoot44.sparse
  · exact W9061605Half.ReflectionRoot45.sparse
  · exact W9061605Half.ReflectionRoot46.sparse
  · exact W9061605Half.ReflectionRoot47.sparse
  · exact W9061605Half.ReflectionRoot48.sparse
  · exact W9061605Half.ReflectionRoot49.sparse
  · exact W9061605Half.ReflectionRoot50.sparse
  · exact W9061605Half.ReflectionRoot51.sparse
  · exact W9061605Half.ReflectionRoot52.sparse
  · exact W9061605Half.ReflectionRoot53.sparse
  · exact W9061605Half.ReflectionRoot54.sparse
  · exact W9061605Half.ReflectionRoot55.sparse
  · exact W9061605Half.ReflectionRoot56.sparse
  · exact W9061605Half.ReflectionRoot57.sparse
  · exact W9061605Half.ReflectionRoot58.sparse
  · exact W9061605Half.ReflectionRoot59.sparse
  · exact W9061605Half.ReflectionRoot60.sparse
  · exact W9061605Half.ReflectionRoot61.sparse
  · exact W9061605Half.ReflectionRoot62.sparse
  · exact W9061605Half.ReflectionRoot63.sparse
theorem reflection_sparse_half (w : W9061605Half.V → ℝ) (hw : ∀ x, 0 ≤ w x) (hn : (∑ x, w x) = 1)
    (fixed : ∀ x y, group x = group y → w x = w y)
    (hind : ∀ s : W9061605Half.V → Bool, independent s → (∑ x, if s x then w x else 0) ≤ 2/5) :
    ∃ h : W9061605Half.V → ℝ, (∀ x, 0 ≤ h x ∧ h x ≤ w x) ∧ (∑ x, h x) = 1/2 ∧
      W160Interpolation.edge W9061605Half.rel h h ≤ 1/25 :=
  sparse_for_reflection_of_cells all_cells w hw hn fixed hind
end W9061605Reflection
#print axioms W9061605Reflection.reflection_sparse_half
