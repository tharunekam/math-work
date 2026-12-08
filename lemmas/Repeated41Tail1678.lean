import Repeated41TailRowsAll
import Repeated41Tail1523

namespace Repeated41Tail1678
open Repeated41TailRows Repeated41TailPratt

set_option maxRecDepth 8192

private def extraRows : List (Nat × List Nat) := [
  (131,[269665073, 2140199, 29]),
  (179,[31815461, 19]),
  (211,[95110361, 587101, 373]),
  (233,[3108221, 37]),
  (241,[3533694129556768659166595001485837028996511802181406170435598282024550401, 577]),
  (257,[28564009, 71]),
  (283,[3108270227561166513471139050917630250627849827446163307471742778796333223910258298061, 37]),
  (353,[18347988927920572092886567162416695526372519913346248798338768106859275713914500070771500472538615219486721, 193]),
  (547,[67887077, 1616359, 17]),
  (641,[62248793, 1487]),
  (443,[773339215189, 17]),
  (593,[23360190343863455255753897, 53]),
  (643,[7981661881, 53]),
  (683,[1951402384429, 195140238443, 2861]),
  (769,[1508116661, 6444943, 11]),
  (811,[5336381, 331]),
  (857,[4702664630197, 227]),
  (907,[36684968468392674349, 139]),
  (953,[20405494957, 139]),
  (977,[36716449417, 11]),
  (1049,[4640777, 347]),
  (1171,[13152673, 19]),
  (1193,[55665356141, 11]),
  (1201,[2786321, 11]),
  (1259,[28277141, 1559]),
  (1283,[35564761, 23]),
  (1321,[592880653, 47]),
  (1433,[110366155999741, 19]),
  (1459,[30277164043193, 53]),
  (1481,[3424073, 31]),
  (1483,[26071141, 13035571, 11]),
  (1499,[36123396542237915182866917, 29])]

private theorem extra_in : extraRows.all (fun r => decide (r∈Repeated41Tail1523.rows))=true := by
  decide +kernel

def rows : List (Nat × List Nat) := Repeated41TailRowsAll.groups.flatten ++ extraRows

theorem certified (lucas : Lucas) (r : Nat × List Nat) (hr : r∈rows) : rowB r=true := by
  rcases List.mem_append.mp hr with old|extra
  · obtain ⟨g,hg,hm⟩ := List.mem_flatten.mp old
    exact Repeated41TailRowsAll.certified hg hm
  · have hm : r∈Repeated41Tail1523.rows := of_decide_eq_true (List.all_eq_true.mp extra_in r extra)
    exact row_transfer (Repeated41TailPrattData.numbers_checked lucas) r
      (List.all_eq_true.mp Repeated41Tail1523.rows_checked r hm)

theorem row_count : rows.length=1678 := by decide +kernel

end Repeated41Tail1678
