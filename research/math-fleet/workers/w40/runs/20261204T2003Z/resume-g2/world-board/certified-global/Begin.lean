import CertifiedWaves
import GlobalInitial

namespace W40CertifiedGlobal
open W40PackedBoard W40SharedWorlds W40Joint W40CertifiedWaves

def initial : Certified members := start members W40TrieGlobalInitial.normalized

/-- The proof term carries the exact normalized columns and the invariant for all compatible colorings. -/
def advance (wave page : Nat) (old : Certified members)
    (cache : {b : Board // run (liveMask 17329) (W40DirectedWorlds.directedBlock wave page) old.val = b}) :
    Certified members := next old _ 17329 cache

theorem done (last : Certified members)
    (closed : conflicts last.val 1040 &&& liveMask 17329 = liveMask 17329) {i : Nat} (low : i < 1899)
    (audit : Audited) {h : W40Coloring.Coloring}
    (hp : W40Reflection.Holds h (W40PairData.cube (W40PairData.left (W40FullPairs.record i))))
    (hq : W40Reflection.Holds (W40Reflection.mirror h) (W40PairData.cube (W40PairData.right (W40FullPairs.record i)))) :
    W40Reflection.Target h := W40CertifiedWaves.geometric (width := 17329) low audit last W40TrieGlobalInitial.width closed hp hq

end W40CertifiedGlobal
#print axioms W40CertifiedGlobal.initial
#print axioms W40CertifiedGlobal.done
