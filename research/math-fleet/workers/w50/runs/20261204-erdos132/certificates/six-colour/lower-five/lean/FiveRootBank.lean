import FiveRootPage00
import FiveRootPage01
import FiveRootPage02
import FiveRootPage03
import FiveRootPage04
import FiveRootPage05
import FiveRootPage06
import FiveRootPage07
import FiveRootPage08
import FiveRootPage09
import FiveRootPage10
import FiveRootPage11
import FiveRootPage12
import FiveRootPage13
import FiveRootPage14
import FiveRootPage15
import FiveRootPage16
import FiveRootPage17
import FiveRootPage18
import FiveRootPage19
import FiveRootPage20
import FiveRootPage21
import FiveRootPage22
import FiveRootPage23

namespace Erdos132.FiveSixSeed
def pages : List Page := [FiveRootPage00.page,FiveRootPage01.page,FiveRootPage02.page,FiveRootPage03.page,FiveRootPage04.page,FiveRootPage05.page,FiveRootPage06.page,FiveRootPage07.page,FiveRootPage08.page,FiveRootPage09.page,FiveRootPage10.page,FiveRootPage11.page,FiveRootPage12.page,FiveRootPage13.page,FiveRootPage14.page,FiveRootPage15.page,FiveRootPage16.page,FiveRootPage17.page,FiveRootPage18.page,FiveRootPage19.page,FiveRootPage20.page,FiveRootPage21.page,FiveRootPage22.page,FiveRootPage23.page]

theorem checked : pages.all Page.good=true := by
  simp only [pages,List.all_cons,List.all_nil,FiveRootPage00.checked,FiveRootPage01.checked,FiveRootPage02.checked,FiveRootPage03.checked,FiveRootPage04.checked,FiveRootPage05.checked,FiveRootPage06.checked,FiveRootPage07.checked,FiveRootPage08.checked,FiveRootPage09.checked,FiveRootPage10.checked,FiveRootPage11.checked,FiveRootPage12.checked,FiveRootPage13.checked,FiveRootPage14.checked,FiveRootPage15.checked,FiveRootPage16.checked,FiveRootPage17.checked,FiveRootPage18.checked,FiveRootPage19.checked,FiveRootPage20.checked,FiveRootPage21.checked,FiveRootPage22.checked,FiveRootPage23.checked,Bool.and_self]

end Erdos132.FiveSixSeed
#print axioms Erdos132.FiveSixSeed.checked
