import T324fCell23609
import T324fCell6073
import T324fCell19889
import T324fCell10061
import T324fCell12889
import T324fCell13921
import T324fCell19469
import T324fCell20441
import T324fCell24029
import T324fCell18433
import T324fCell7949
import T324fCell17257
import T324fCell22093
import T324fCell7109
import T324fCell9769
import T324fCell19753
import T324fCell20233
import T324fCell21821
import T324fCell21929
import T324fCell21757
import T324fCell11801
import T324fCell17189
import T324fCell18041
import T324fCell20369
import T324fCell20693
import T324fCell24473
import T324fCell8929
import T324fCell13537
import T324fCell7001
import T324fCell9221

namespace WitegGuardedThirty324f
open WitegForest WitegNumericInstructions

private theorem addCell {m : Mode} {w c : Nat} {ws cs : List Nat}
    (row : test m w c = true) (tail : verify m ws cs = true) :
    verify m (w :: ws) (c :: cs) = true := by
  simp only [verify, Bool.and_eq_true]
  exact ⟨row, tail⟩

set_option maxRecDepth 100000 in
theorem verified : verify .ordinary [23609, 6073, 19889, 10061, 12889, 13921, 19469, 20441, 24029, 18433, 7949, 17257, 22093, 7109, 9769, 19753, 20233, 21821, 21929, 21757, 11801, 17189, 18041, 20369, 20693, 24473, 8929, 13537, 7001, 9221]
    [0x1b80fb5d6dfaeadbaf6bb68eb68ddabbb7b7aeef77bdf568ed7db6b5b28,
     0xf007daeb6fd756c6defad1d6d1beaeedf77aeef77bdf568ed7db6b5b28,
     0x780fbeafb6b6cd8dbabfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
     0x1e00fb4076d7dabbad8fd756dbb475dad1b7b7bd777bef7d5a37db6b5b2e,
     0x3c07df576b6f5f5f5affb56dbb47d6d1b7b7bd777bef7d5a37db6b5b2a,
     0x3c07db5befabaeb18debedd5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
     0x3c01f6bac63aebd751baf5f57683ada3b5bdbdebbbddef7d5a37db6b5b2c,
     0x1e03ed75b75e8fad6dd6eb5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2f,
     0x1e03efabadbdd6375d6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2e,
     0x780fbeafb6b6c360dbabfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
     0x7803fb5d6fb58e36daea37d7d5da0eb68eb7b7bd777bef7d5a37db6b5b29,
     0x7803ed75b18eaebad756dbb475d6d1b7b7bd777bef7d5d406fb6d7d5aed29,
     0xf01f7d5dadb5f5d6babaeb5da0eb7568fab7b7bd777bef7d5a37db6b5b27,
     0x780fefeaed6dfd7d6bffed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
     0x3c07df57f6d6dd75ddaffb56dbb47d6d1b7b7bd777bef7d5a37db6b5b2c,
     0xf0007daf5b07ebab1bbfd5db41d77b5a0dbdbdebbbddef7d5a37db6b5b28,
     0x7803ed756ebad8eba3ead7aeadb768ebad1b7b7bd777bef7d5a37db6b5b2b,
     0x78037daebb5bf46eddbaef5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b27,
     0x3c07df576b6ebead75d6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2a,
     0x780fbeaeb75afd7fdabaeb5da0eb7568fab7b7bd777bef7d5a37db6b5b27,
     0x1e03efabb5b75d7f5fd6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2b,
     0xf01dbeefabedadbeeeaffdd5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2b,
     0x1e03efabedadbad68dbbabfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2f,
     0x1e00fed758c76bad7aea36f5f57683ada3b5bdbdebbbddef7d5a37db6b5b2b,
     0x1e03fbfabb5b75d75d6bffed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2c,
     0xf01fdfd5d6dd75ebffed5badda3aed6d1b7b7bd777bef7d5a37db6b5b2b,
     0x7803ed76b6fd756c75b6dbeda3ada37d5ddbeef5ddeef7bead1d7db6b5b28,
     0x3c7d01f6badbadaebad756dbb475b46dedef5ddefbdf568ec6fb6d6beaed2e,
     0xf01f6badf577aeafabadda009ef7abadf51b7b7bd777bef7d5a37db6b5b2c,
     0x7803ab6bb75f6bafb5bf5f7bab6dda3aed1b7b7bd777bef7d5a37db6b5b2e] = true :=
  addCell WitegTransport324f.packed23609 (addCell WitegTransport324f.packed6073 (addCell WitegTransport324f.packed19889 (addCell WitegTransport324f.packed10061 (addCell WitegTransport324f.packed12889 (addCell WitegTransport324f.packed13921 (addCell WitegTransport324f.packed19469 (addCell WitegTransport324f.packed20441 (addCell WitegTransport324f.packed24029 (addCell WitegTransport324f.packed18433 (addCell WitegTransport324f.packed7949 (addCell WitegTransport324f.packed17257 (addCell WitegTransport324f.packed22093 (addCell WitegTransport324f.packed7109 (addCell WitegTransport324f.packed9769 (addCell WitegTransport324f.packed19753 (addCell WitegTransport324f.packed20233 (addCell WitegTransport324f.packed21821 (addCell WitegTransport324f.packed21929 (addCell WitegTransport324f.packed21757 (addCell WitegTransport324f.packed11801 (addCell WitegTransport324f.packed17189 (addCell WitegTransport324f.packed18041 (addCell WitegTransport324f.packed20369 (addCell WitegTransport324f.packed20693 (addCell WitegTransport324f.packed24473 (addCell WitegTransport324f.packed8929 (addCell WitegTransport324f.packed13537 (addCell WitegTransport324f.packed7001 (addCell WitegTransport324f.packed9221 (rfl))))))))))))))))))))))))))))))

#print axioms verified
end WitegGuardedThirty324f
