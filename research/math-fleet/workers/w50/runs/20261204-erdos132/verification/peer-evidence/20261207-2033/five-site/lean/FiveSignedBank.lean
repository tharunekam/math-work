import FiveSigned00
import FiveSigned01
import FiveSigned02
import FiveSigned03
import FiveSigned04
import FiveSigned05
import FiveSigned06
import FiveSigned07
import FiveSigned08
import FiveSigned09
import FiveSigned10
import FiveSigned11
import FiveSigned12
import FiveSigned13
import FiveSigned14
import FiveSigned15
import FiveSigned16

namespace Erdos132.FiveSixSeed
def signed : List Signed := FiveSigned00.bank ++ FiveSigned01.bank ++ FiveSigned02.bank ++ FiveSigned03.bank ++ FiveSigned04.bank ++ FiveSigned05.bank ++ FiveSigned06.bank ++ FiveSigned07.bank ++ FiveSigned08.bank ++ FiveSigned09.bank ++ FiveSigned10.bank ++ FiveSigned11.bank ++ FiveSigned12.bank ++ FiveSigned13.bank ++ FiveSigned14.bank ++ FiveSigned15.bank ++ FiveSigned16.bank

theorem all_signed : signed.all Signed.valid=true := by
  simp only [signed,List.all_append,FiveSigned00.verified,FiveSigned01.verified,FiveSigned02.verified,FiveSigned03.verified,FiveSigned04.verified,FiveSigned05.verified,FiveSigned06.verified,FiveSigned07.verified,FiveSigned08.verified,FiveSigned09.verified,FiveSigned10.verified,FiveSigned11.verified,FiveSigned12.verified,FiveSigned13.verified,FiveSigned14.verified,FiveSigned15.verified,FiveSigned16.verified,Bool.and_self]

theorem negative_binding : (signed.map Signed.key).toArray=negativeKeys := by decide +kernel

end Erdos132.FiveSixSeed
#print axioms Erdos132.FiveSixSeed.all_signed
#print axioms Erdos132.FiveSixSeed.negative_binding
