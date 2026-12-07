import TenSparsePhysicalSoundness
import TenSparseEmbeddings00
import TenSparseEmbeddings01
import TenSparseEmbeddings02
import TenSparseEmbeddings03
import TenSparseEmbeddings04
import TenSparseEmbeddings05
import TenSparseEmbeddings06
import TenSparseEmbeddings07
import TenSparseEmbeddings08
import TenSparseEmbeddings09
import TenSparseEmbeddings10

namespace Erdos132.TenSparseObstructions
open Erdos132.PatternRestriction (Realizable)
open Erdos132.FiveColourEmbedding (hue)

def terminals : List Row := TenSparseEmbeddings00.rows ++ TenSparseEmbeddings01.rows ++ TenSparseEmbeddings02.rows ++ TenSparseEmbeddings03.rows ++ TenSparseEmbeddings04.rows ++ TenSparseEmbeddings05.rows ++ TenSparseEmbeddings06.rows ++ TenSparseEmbeddings07.rows ++ TenSparseEmbeddings08.rows ++ TenSparseEmbeddings09.rows ++ TenSparseEmbeddings10.rows

theorem all_attached : terminals.all attached = true := by
  simp only [terminals,List.all_append,TenSparseEmbeddings00.checked,TenSparseEmbeddings01.checked,TenSparseEmbeddings02.checked,TenSparseEmbeddings03.checked,TenSparseEmbeddings04.checked,TenSparseEmbeddings05.checked,TenSparseEmbeddings06.checked,TenSparseEmbeddings07.checked,TenSparseEmbeddings08.checked,TenSparseEmbeddings09.checked,TenSparseEmbeddings10.checked,Bool.and_self]

theorem all_excluded {r : Row} (hr : r∈terminals) :
    ¬ Realizable (hue (n:=10) (k:=5) r.large) :=
  physically_excluded (List.all_eq_true.mp all_attached r hr)

theorem exact_count : terminals.length = 337 := by decide +kernel

end Erdos132.TenSparseObstructions
#print axioms Erdos132.TenSparseObstructions.all_excluded
#print axioms Erdos132.TenSparseObstructions.exact_count
