import PhysicalWordRestriction
import TwelveFifthGramR06J0
import TwelveFifthGramR06J1
import TwelveFifthGramR06J2
import TwelveFifthGramR06J3
import TwelveFifthGramR06J4
import TwelveFifthGramR11J0
import TwelveFifthGramR11J1
import TwelveFifthGramR11J2
import TwelveFifthGramR11J3
import TwelveFifthGramR11J4

namespace Erdos132.UncappedTwelve
open Erdos132.PackedSubword (Realizes signed_rejects)

theorem noPair6_0 : ¬Realizes 9 5 20283846763214343737195732144192 :=
  signed_rejects (by decide) C6.cert0 C6.clean0
#print axioms noPair6_0

theorem noPair6_1 : ¬Realizes 9 5 60848665970517684585090234716224 :=
  signed_rejects (by decide) C6.cert1 C6.clean1
#print axioms noPair6_1

theorem noPair6_2 : ¬Realizes 9 5 101413485177821025432984737288256 :=
  signed_rejects (by decide) C6.cert2 C6.clean2
#print axioms noPair6_2

theorem noPair6_3 : ¬Realizes 9 5 141978304385124366280879239860288 :=
  signed_rejects (by decide) C6.cert3 C6.clean3
#print axioms noPair6_3

theorem noPair6_4 : ¬Realizes 9 5 182543123592427707128773742432320 :=
  signed_rejects (by decide) C6.cert4 C6.clean4
#print axioms noPair6_4

theorem noPair11_0 : ¬Realizes 9 5 20285391722009968639074000962624 :=
  signed_rejects (by decide) C11.cert0 C11.clean0
#print axioms noPair11_0

theorem noPair11_1 : ¬Realizes 9 5 60850210929313309486968503534656 :=
  signed_rejects (by decide) C11.cert1 C11.clean1
#print axioms noPair11_1

theorem noPair11_2 : ¬Realizes 9 5 101415030136616650334863006106688 :=
  signed_rejects (by decide) C11.cert2 C11.clean2
#print axioms noPair11_2

theorem noPair11_3 : ¬Realizes 9 5 141979849343919991182757508678720 :=
  signed_rejects (by decide) C11.cert3 C11.clean3
#print axioms noPair11_3

theorem noPair11_4 : ¬Realizes 9 5 182544668551223332030652011250752 :=
  signed_rejects (by decide) C11.cert4 C11.clean4
#print axioms noPair11_4

end Erdos132.UncappedTwelve
