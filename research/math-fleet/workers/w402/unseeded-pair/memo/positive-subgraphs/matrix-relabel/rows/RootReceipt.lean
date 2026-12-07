import Header0
import Header256
import Header512
import Header768
import Header1024
import Equality0
import Equality96
import Equality192
import Equality288
import Equality384
import Equality480
import Equality576
import Equality672
import Equality768
import Equality864
import Equality960
import Equality1056

namespace W402.RootProbe

theorem all_headers : Covered headersAgree 0 1064 :=
  (join (join header_0_256 header_256_512) (join header_512_768 (join header_768_1024 header_1024_1064)))

theorem all_roots : Covered rowsAgree 0 1063 :=
  (join (join (join row_0_96 (join row_96_192 row_192_288)) (join row_288_384 (join row_384_480 row_480_576))) (join (join row_576_672 (join row_672_768 row_768_864)) (join row_864_960 (join row_960_1056 row_1056_1063))))

end W402.RootProbe

#print axioms W402.RootProbe.all_headers
#print axioms W402.RootProbe.all_roots
