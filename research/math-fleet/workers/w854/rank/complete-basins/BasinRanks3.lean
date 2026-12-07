import W854Original19

/-! W854 uses the original accepted sieve boundaries from stock run 47722870712.
The segmented sieve and popcount are due to @tushargupta-hy. -/

namespace W854.BasinRanks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_55 : List (ℕ × ℕ) := [(42323,1793271),(42331,1793274),(85739,1798292),(85747,1798293),(125907,1802954),(125915,1802955),(163203,1807279),(163211,1807281),(197803,1811274),(197811,1811275),(229763,1815011),(229771,1815013),(259659,1818550),(259667,1818552)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_55 : PLift (W854.SingleRank18.Checked 14417920 1788307 offsets0_55) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q28920487 : Nat.primeCounting' 28920487 = 1795072 :=
  W854.SingleRank18.point 42323 1793271 W854.SingleRank18.boundary55 checked0_55.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q28920503 : Nat.primeCounting' 28920503 = 1795075 :=
  W854.SingleRank18.point 42331 1793274 W854.SingleRank18.boundary55 checked0_55.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29007319 : Nat.primeCounting' 29007319 = 1800093 :=
  W854.SingleRank18.point 85739 1798292 W854.SingleRank18.boundary55 checked0_55.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29007335 : Nat.primeCounting' 29007335 = 1800094 :=
  W854.SingleRank18.point 85747 1798293 W854.SingleRank18.boundary55 checked0_55.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29087655 : Nat.primeCounting' 29087655 = 1804755 :=
  W854.SingleRank18.point 125907 1802954 W854.SingleRank18.boundary55 checked0_55.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29087671 : Nat.primeCounting' 29087671 = 1804756 :=
  W854.SingleRank18.point 125915 1802955 W854.SingleRank18.boundary55 checked0_55.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29162247 : Nat.primeCounting' 29162247 = 1809080 :=
  W854.SingleRank18.point 163203 1807279 W854.SingleRank18.boundary55 checked0_55.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29162263 : Nat.primeCounting' 29162263 = 1809082 :=
  W854.SingleRank18.point 163211 1807281 W854.SingleRank18.boundary55 checked0_55.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29231447 : Nat.primeCounting' 29231447 = 1813075 :=
  W854.SingleRank18.point 197803 1811274 W854.SingleRank18.boundary55 checked0_55.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29231463 : Nat.primeCounting' 29231463 = 1813076 :=
  W854.SingleRank18.point 197811 1811275 W854.SingleRank18.boundary55 checked0_55.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29295367 : Nat.primeCounting' 29295367 = 1816812 :=
  W854.SingleRank18.point 229763 1815011 W854.SingleRank18.boundary55 checked0_55.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29295383 : Nat.primeCounting' 29295383 = 1816814 :=
  W854.SingleRank18.point 229771 1815013 W854.SingleRank18.boundary55 checked0_55.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29355159 : Nat.primeCounting' 29355159 = 1820351 :=
  W854.SingleRank18.point 259659 1818550 W854.SingleRank18.boundary55 checked0_55.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29355175 : Nat.primeCounting' 29355175 = 1820353 :=
  W854.SingleRank18.point 259667 1818552 W854.SingleRank18.boundary55 checked0_55.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_56 : List (ℕ × ℕ) := [(25827,1821833),(25835,1821834),(52091,1824821),(52099,1824822),(75995,1827594),(76003,1827596),(98179,1830195),(98187,1830198),(118995,1832617),(119003,1832619),(138371,1834850),(138379,1834851),(156227,1836954),(156235,1836955),(173059,1838917),(173067,1838918),(188763,1840794),(188771,1840796),(203779,1842468),(203787,1842469),(217171,1844010),(217179,1844011),(229507,1845417),(229515,1845419),(240763,1846724),(240771,1846726),(251219,1847981),(251227,1847982),(261275,1849178),(261283,1849180)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_56 : PLift (W854.SingleRank18.Checked 14680064 1818844 offsets0_56) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29411783 : Nat.primeCounting' 29411783 = 1823634 :=
  W854.SingleRank18.point 25827 1821833 W854.SingleRank18.boundary56 checked0_56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29411799 : Nat.primeCounting' 29411799 = 1823635 :=
  W854.SingleRank18.point 25835 1821834 W854.SingleRank18.boundary56 checked0_56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29464311 : Nat.primeCounting' 29464311 = 1826622 :=
  W854.SingleRank18.point 52091 1824821 W854.SingleRank18.boundary56 checked0_56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29464327 : Nat.primeCounting' 29464327 = 1826623 :=
  W854.SingleRank18.point 52099 1824822 W854.SingleRank18.boundary56 checked0_56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29512119 : Nat.primeCounting' 29512119 = 1829395 :=
  W854.SingleRank18.point 75995 1827594 W854.SingleRank18.boundary56 checked0_56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29512135 : Nat.primeCounting' 29512135 = 1829397 :=
  W854.SingleRank18.point 76003 1827596 W854.SingleRank18.boundary56 checked0_56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29556487 : Nat.primeCounting' 29556487 = 1831996 :=
  W854.SingleRank18.point 98179 1830195 W854.SingleRank18.boundary56 checked0_56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29556503 : Nat.primeCounting' 29556503 = 1831999 :=
  W854.SingleRank18.point 98187 1830198 W854.SingleRank18.boundary56 checked0_56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29598119 : Nat.primeCounting' 29598119 = 1834418 :=
  W854.SingleRank18.point 118995 1832617 W854.SingleRank18.boundary56 checked0_56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29598135 : Nat.primeCounting' 29598135 = 1834420 :=
  W854.SingleRank18.point 119003 1832619 W854.SingleRank18.boundary56 checked0_56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29636871 : Nat.primeCounting' 29636871 = 1836651 :=
  W854.SingleRank18.point 138371 1834850 W854.SingleRank18.boundary56 checked0_56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29636887 : Nat.primeCounting' 29636887 = 1836652 :=
  W854.SingleRank18.point 138379 1834851 W854.SingleRank18.boundary56 checked0_56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29672583 : Nat.primeCounting' 29672583 = 1838755 :=
  W854.SingleRank18.point 156227 1836954 W854.SingleRank18.boundary56 checked0_56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29672599 : Nat.primeCounting' 29672599 = 1838756 :=
  W854.SingleRank18.point 156235 1836955 W854.SingleRank18.boundary56 checked0_56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29706247 : Nat.primeCounting' 29706247 = 1840718 :=
  W854.SingleRank18.point 173059 1838917 W854.SingleRank18.boundary56 checked0_56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29706263 : Nat.primeCounting' 29706263 = 1840719 :=
  W854.SingleRank18.point 173067 1838918 W854.SingleRank18.boundary56 checked0_56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29737655 : Nat.primeCounting' 29737655 = 1842595 :=
  W854.SingleRank18.point 188763 1840794 W854.SingleRank18.boundary56 checked0_56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29737671 : Nat.primeCounting' 29737671 = 1842597 :=
  W854.SingleRank18.point 188771 1840796 W854.SingleRank18.boundary56 checked0_56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29767687 : Nat.primeCounting' 29767687 = 1844269 :=
  W854.SingleRank18.point 203779 1842468 W854.SingleRank18.boundary56 checked0_56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29767703 : Nat.primeCounting' 29767703 = 1844270 :=
  W854.SingleRank18.point 203787 1842469 W854.SingleRank18.boundary56 checked0_56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29794471 : Nat.primeCounting' 29794471 = 1845811 :=
  W854.SingleRank18.point 217171 1844010 W854.SingleRank18.boundary56 checked0_56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29794487 : Nat.primeCounting' 29794487 = 1845812 :=
  W854.SingleRank18.point 217179 1844011 W854.SingleRank18.boundary56 checked0_56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29819143 : Nat.primeCounting' 29819143 = 1847218 :=
  W854.SingleRank18.point 229507 1845417 W854.SingleRank18.boundary56 checked0_56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29819159 : Nat.primeCounting' 29819159 = 1847220 :=
  W854.SingleRank18.point 229515 1845419 W854.SingleRank18.boundary56 checked0_56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29841655 : Nat.primeCounting' 29841655 = 1848525 :=
  W854.SingleRank18.point 240763 1846724 W854.SingleRank18.boundary56 checked0_56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29841671 : Nat.primeCounting' 29841671 = 1848527 :=
  W854.SingleRank18.point 240771 1846726 W854.SingleRank18.boundary56 checked0_56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29862567 : Nat.primeCounting' 29862567 = 1849782 :=
  W854.SingleRank18.point 251219 1847981 W854.SingleRank18.boundary56 checked0_56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29862583 : Nat.primeCounting' 29862583 = 1849783 :=
  W854.SingleRank18.point 251227 1847982 W854.SingleRank18.boundary56 checked0_56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29882679 : Nat.primeCounting' 29882679 = 1850979 :=
  W854.SingleRank18.point 261275 1849178 W854.SingleRank18.boundary56 checked0_56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29882695 : Nat.primeCounting' 29882695 = 1850981 :=
  W854.SingleRank18.point 261283 1849180 W854.SingleRank18.boundary56 checked0_56.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_57 : List (ℕ × ℕ) := [(8715,1850311),(8723,1850312),(17771,1851348),(17779,1851349),(26067,1852326),(26075,1852328),(33899,1853278),(33907,1853280),(41507,1854141),(41515,1854143),(48419,1854945),(48427,1854948),(54843,1855709),(54851,1855710),(60955,1856425),(60963,1856427),(66683,1857123),(66691,1857126),(72275,1857764),(72283,1857766),(77403,1858358),(77411,1858359),(82147,1858913),(82155,1858915),(86587,1859409),(86595,1859410),(90555,1859890),(90563,1859891),(94403,1860332),(94411,1860336),(97955,1860755),(97963,1860758),(101339,1861176),(101347,1861178),(104699,1861571),(104707,1861574),(107867,1861924),(107875,1861928),(108136,1861956),(108145,1861957),(110699,1862237),(110707,1862238),(113179,1862533),(113187,1862536),(115563,1862791),(115571,1862792),(117611,1863047),(117619,1863048),(119659,1863275),(119667,1863277),(121491,1863495),(121499,1863498),(123259,1863705),(123267,1863707),(124923,1863909),(124931,1863910),(126555,1864101),(126563,1864103),(128099,1864273),(128107,1864274),(129467,1864443),(129475,1864445),(130835,1864615),(130843,1864617),(132211,1864786),(132219,1864788),(133579,1864934),(133587,1864935),(134755,1865066),(134763,1865067),(135811,1865185),(135819,1865187),(136763,1865302),(136771,1865304),(137699,1865407),(137707,1865409),(138539,1865496),(138547,1865498),(139251,1865571),(139259,1865572),(139851,1865643),(139859,1865644),(140427,1865700),(140435,1865701),(140883,1865747),(140891,1865748),(141259,1865794),(141267,1865795),(141635,1865837),(141643,1865839),(141979,1865878),(141987,1865880),(142307,1865905),(142315,1865906),(142523,1865937),(142531,1865938),(142779,1865969),(142787,1865971),(143035,1866003),(143043,1866004),(143307,1866030),(143315,1866031),(143523,1866057),(143531,1866059),(143747,1866082),(143755,1866083),(143939,1866109),(143947,1866111),(144155,1866137),(144163,1866139),(144379,1866153),(144387,1866155),(144515,1866170),(144523,1866171),(144643,1866188),(144651,1866189),(144787,1866208),(144795,1866209),(144947,1866227),(144955,1866228),(145099,1866245),(145107,1866247),(145243,1866259),(145251,1866260),(145355,1866271),(145363,1866274),(145451,1866282),(145459,1866283),(145539,1866292),(145547,1866293),(145619,1866299),(145627,1866300),(145675,1866308),(145683,1866309),(145747,1866318),(145755,1866320),(145835,1866327),(145843,1866330),(145915,1866338),(145923,1866340),(145995,1866347),(146003,1866350),(146059,1866356),(146067,1866358),(146131,1866366),(146139,1866368),(146211,1866377),(146219,1866378),(146299,1866384),(146307,1866385),(146355,1866391),(146363,1866392),(146411,1866396),(146419,1866398),(146459,1866401),(146467,1866403),(146499,1866405),(146507,1866407),(146523,1866410),(146531,1866413),(146579,1866422),(146587,1866424),(146667,1866433),(146675,1866434),(146747,1866440),(146755,1866442),(146803,1866448),(146811,1866449),(146867,1866451),(146875,1866453),(146891,1866454),(146899,1866455),(146915,1866456),(146923,1866458),(146939,1866458),(146947,1866460),(146955,1866461),(146963,1866462),(146971,1866462),(146979,1866464),(146987,1866464),(146995,1866466),(147003,1866467),(147011,1866469),(147019,1866470),(147027,1866472),(147051,1866476),(147059,1866478),(147091,1866482),(147099,1866484),(147139,1866489),(147147,1866490),(147195,1866496),(147203,1866497),(147251,1866501),(147259,1866503),(147291,1866506),(147299,1866507),(147331,1866508),(147339,1866509),(147347,1866509),(147355,1866511),(147363,1866512),(147371,1866514),(147379,1866516),(147395,1866517),(147403,1866518),(147419,1866518),(147427,1866519),(147435,1866520),(147443,1866520),(169164,1869061),(169173,1869062)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_57 : PLift (W854.SingleRank18.Checked 14942208 1849279 offsets0_57) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29901847 : Nat.primeCounting' 29901847 = 1852112 :=
  W854.SingleRank18.point 8715 1850311 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29901863 : Nat.primeCounting' 29901863 = 1852113 :=
  W854.SingleRank18.point 8723 1850312 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29919959 : Nat.primeCounting' 29919959 = 1853149 :=
  W854.SingleRank18.point 17771 1851348 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29919975 : Nat.primeCounting' 29919975 = 1853150 :=
  W854.SingleRank18.point 17779 1851349 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29936551 : Nat.primeCounting' 29936551 = 1854127 :=
  W854.SingleRank18.point 26067 1852326 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29936567 : Nat.primeCounting' 29936567 = 1854129 :=
  W854.SingleRank18.point 26075 1852328 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29952215 : Nat.primeCounting' 29952215 = 1855079 :=
  W854.SingleRank18.point 33899 1853278 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29952231 : Nat.primeCounting' 29952231 = 1855081 :=
  W854.SingleRank18.point 33907 1853280 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29967431 : Nat.primeCounting' 29967431 = 1855942 :=
  W854.SingleRank18.point 41507 1854141 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29967447 : Nat.primeCounting' 29967447 = 1855944 :=
  W854.SingleRank18.point 41515 1854143 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29981255 : Nat.primeCounting' 29981255 = 1856746 :=
  W854.SingleRank18.point 48419 1854945 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29981271 : Nat.primeCounting' 29981271 = 1856749 :=
  W854.SingleRank18.point 48427 1854948 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29994103 : Nat.primeCounting' 29994103 = 1857510 :=
  W854.SingleRank18.point 54843 1855709 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29994119 : Nat.primeCounting' 29994119 = 1857511 :=
  W854.SingleRank18.point 54851 1855710 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30006327 : Nat.primeCounting' 30006327 = 1858226 :=
  W854.SingleRank18.point 60955 1856425 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30006343 : Nat.primeCounting' 30006343 = 1858228 :=
  W854.SingleRank18.point 60963 1856427 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30017783 : Nat.primeCounting' 30017783 = 1858924 :=
  W854.SingleRank18.point 66683 1857123 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30017799 : Nat.primeCounting' 30017799 = 1858927 :=
  W854.SingleRank18.point 66691 1857126 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30028967 : Nat.primeCounting' 30028967 = 1859565 :=
  W854.SingleRank18.point 72275 1857764 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30028983 : Nat.primeCounting' 30028983 = 1859567 :=
  W854.SingleRank18.point 72283 1857766 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30039223 : Nat.primeCounting' 30039223 = 1860159 :=
  W854.SingleRank18.point 77403 1858358 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30039239 : Nat.primeCounting' 30039239 = 1860160 :=
  W854.SingleRank18.point 77411 1858359 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30048711 : Nat.primeCounting' 30048711 = 1860714 :=
  W854.SingleRank18.point 82147 1858913 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30048727 : Nat.primeCounting' 30048727 = 1860716 :=
  W854.SingleRank18.point 82155 1858915 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30057591 : Nat.primeCounting' 30057591 = 1861210 :=
  W854.SingleRank18.point 86587 1859409 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30057607 : Nat.primeCounting' 30057607 = 1861211 :=
  W854.SingleRank18.point 86595 1859410 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30065527 : Nat.primeCounting' 30065527 = 1861691 :=
  W854.SingleRank18.point 90555 1859890 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30065543 : Nat.primeCounting' 30065543 = 1861692 :=
  W854.SingleRank18.point 90563 1859891 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30073223 : Nat.primeCounting' 30073223 = 1862133 :=
  W854.SingleRank18.point 94403 1860332 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30073239 : Nat.primeCounting' 30073239 = 1862137 :=
  W854.SingleRank18.point 94411 1860336 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30080327 : Nat.primeCounting' 30080327 = 1862556 :=
  W854.SingleRank18.point 97955 1860755 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30080343 : Nat.primeCounting' 30080343 = 1862559 :=
  W854.SingleRank18.point 97963 1860758 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30087095 : Nat.primeCounting' 30087095 = 1862977 :=
  W854.SingleRank18.point 101339 1861176 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30087111 : Nat.primeCounting' 30087111 = 1862979 :=
  W854.SingleRank18.point 101347 1861178 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30093815 : Nat.primeCounting' 30093815 = 1863372 :=
  W854.SingleRank18.point 104699 1861571 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30093831 : Nat.primeCounting' 30093831 = 1863375 :=
  W854.SingleRank18.point 104707 1861574 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30100151 : Nat.primeCounting' 30100151 = 1863725 :=
  W854.SingleRank18.point 107867 1861924 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30100167 : Nat.primeCounting' 30100167 = 1863729 :=
  W854.SingleRank18.point 107875 1861928 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30100689 : Nat.primeCounting' 30100689 = 1863757 :=
  W854.SingleRank18.point 108136 1861956 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30100706 : Nat.primeCounting' 30100706 = 1863758 :=
  W854.SingleRank18.point 108145 1861957 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30105815 : Nat.primeCounting' 30105815 = 1864038 :=
  W854.SingleRank18.point 110699 1862237 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30105831 : Nat.primeCounting' 30105831 = 1864039 :=
  W854.SingleRank18.point 110707 1862238 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30110775 : Nat.primeCounting' 30110775 = 1864334 :=
  W854.SingleRank18.point 113179 1862533 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30110791 : Nat.primeCounting' 30110791 = 1864337 :=
  W854.SingleRank18.point 113187 1862536 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30115543 : Nat.primeCounting' 30115543 = 1864592 :=
  W854.SingleRank18.point 115563 1862791 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30115559 : Nat.primeCounting' 30115559 = 1864593 :=
  W854.SingleRank18.point 115571 1862792 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30119639 : Nat.primeCounting' 30119639 = 1864848 :=
  W854.SingleRank18.point 117611 1863047 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30119655 : Nat.primeCounting' 30119655 = 1864849 :=
  W854.SingleRank18.point 117619 1863048 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30123735 : Nat.primeCounting' 30123735 = 1865076 :=
  W854.SingleRank18.point 119659 1863275 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30123751 : Nat.primeCounting' 30123751 = 1865078 :=
  W854.SingleRank18.point 119667 1863277 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30127399 : Nat.primeCounting' 30127399 = 1865296 :=
  W854.SingleRank18.point 121491 1863495 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30127415 : Nat.primeCounting' 30127415 = 1865299 :=
  W854.SingleRank18.point 121499 1863498 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30130935 : Nat.primeCounting' 30130935 = 1865506 :=
  W854.SingleRank18.point 123259 1863705 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30130951 : Nat.primeCounting' 30130951 = 1865508 :=
  W854.SingleRank18.point 123267 1863707 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30134263 : Nat.primeCounting' 30134263 = 1865710 :=
  W854.SingleRank18.point 124923 1863909 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30134279 : Nat.primeCounting' 30134279 = 1865711 :=
  W854.SingleRank18.point 124931 1863910 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30137527 : Nat.primeCounting' 30137527 = 1865902 :=
  W854.SingleRank18.point 126555 1864101 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30137543 : Nat.primeCounting' 30137543 = 1865904 :=
  W854.SingleRank18.point 126563 1864103 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30140615 : Nat.primeCounting' 30140615 = 1866074 :=
  W854.SingleRank18.point 128099 1864273 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30140631 : Nat.primeCounting' 30140631 = 1866075 :=
  W854.SingleRank18.point 128107 1864274 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30143351 : Nat.primeCounting' 30143351 = 1866244 :=
  W854.SingleRank18.point 129467 1864443 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30143367 : Nat.primeCounting' 30143367 = 1866246 :=
  W854.SingleRank18.point 129475 1864445 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30146087 : Nat.primeCounting' 30146087 = 1866416 :=
  W854.SingleRank18.point 130835 1864615 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30146103 : Nat.primeCounting' 30146103 = 1866418 :=
  W854.SingleRank18.point 130843 1864617 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30148839 : Nat.primeCounting' 30148839 = 1866587 :=
  W854.SingleRank18.point 132211 1864786 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30148855 : Nat.primeCounting' 30148855 = 1866589 :=
  W854.SingleRank18.point 132219 1864788 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30151575 : Nat.primeCounting' 30151575 = 1866735 :=
  W854.SingleRank18.point 133579 1864934 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30151591 : Nat.primeCounting' 30151591 = 1866736 :=
  W854.SingleRank18.point 133587 1864935 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30153927 : Nat.primeCounting' 30153927 = 1866867 :=
  W854.SingleRank18.point 134755 1865066 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30153943 : Nat.primeCounting' 30153943 = 1866868 :=
  W854.SingleRank18.point 134763 1865067 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30156039 : Nat.primeCounting' 30156039 = 1866986 :=
  W854.SingleRank18.point 135811 1865185 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30156055 : Nat.primeCounting' 30156055 = 1866988 :=
  W854.SingleRank18.point 135819 1865187 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30157943 : Nat.primeCounting' 30157943 = 1867103 :=
  W854.SingleRank18.point 136763 1865302 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30157959 : Nat.primeCounting' 30157959 = 1867105 :=
  W854.SingleRank18.point 136771 1865304 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30159815 : Nat.primeCounting' 30159815 = 1867208 :=
  W854.SingleRank18.point 137699 1865407 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30159831 : Nat.primeCounting' 30159831 = 1867210 :=
  W854.SingleRank18.point 137707 1865409 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30161495 : Nat.primeCounting' 30161495 = 1867297 :=
  W854.SingleRank18.point 138539 1865496 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30161511 : Nat.primeCounting' 30161511 = 1867299 :=
  W854.SingleRank18.point 138547 1865498 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30162919 : Nat.primeCounting' 30162919 = 1867372 :=
  W854.SingleRank18.point 139251 1865571 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30162935 : Nat.primeCounting' 30162935 = 1867373 :=
  W854.SingleRank18.point 139259 1865572 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30164119 : Nat.primeCounting' 30164119 = 1867444 :=
  W854.SingleRank18.point 139851 1865643 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30164135 : Nat.primeCounting' 30164135 = 1867445 :=
  W854.SingleRank18.point 139859 1865644 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30165271 : Nat.primeCounting' 30165271 = 1867501 :=
  W854.SingleRank18.point 140427 1865700 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30165287 : Nat.primeCounting' 30165287 = 1867502 :=
  W854.SingleRank18.point 140435 1865701 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30166183 : Nat.primeCounting' 30166183 = 1867548 :=
  W854.SingleRank18.point 140883 1865747 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30166199 : Nat.primeCounting' 30166199 = 1867549 :=
  W854.SingleRank18.point 140891 1865748 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30166935 : Nat.primeCounting' 30166935 = 1867595 :=
  W854.SingleRank18.point 141259 1865794 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30166951 : Nat.primeCounting' 30166951 = 1867596 :=
  W854.SingleRank18.point 141267 1865795 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30167687 : Nat.primeCounting' 30167687 = 1867638 :=
  W854.SingleRank18.point 141635 1865837 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30167703 : Nat.primeCounting' 30167703 = 1867640 :=
  W854.SingleRank18.point 141643 1865839 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30168375 : Nat.primeCounting' 30168375 = 1867679 :=
  W854.SingleRank18.point 141979 1865878 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30168391 : Nat.primeCounting' 30168391 = 1867681 :=
  W854.SingleRank18.point 141987 1865880 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30169031 : Nat.primeCounting' 30169031 = 1867706 :=
  W854.SingleRank18.point 142307 1865905 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30169047 : Nat.primeCounting' 30169047 = 1867707 :=
  W854.SingleRank18.point 142315 1865906 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30169463 : Nat.primeCounting' 30169463 = 1867738 :=
  W854.SingleRank18.point 142523 1865937 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30169479 : Nat.primeCounting' 30169479 = 1867739 :=
  W854.SingleRank18.point 142531 1865938 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30169975 : Nat.primeCounting' 30169975 = 1867770 :=
  W854.SingleRank18.point 142779 1865969 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30169991 : Nat.primeCounting' 30169991 = 1867772 :=
  W854.SingleRank18.point 142787 1865971 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30170487 : Nat.primeCounting' 30170487 = 1867804 :=
  W854.SingleRank18.point 143035 1866003 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30170503 : Nat.primeCounting' 30170503 = 1867805 :=
  W854.SingleRank18.point 143043 1866004 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30171031 : Nat.primeCounting' 30171031 = 1867831 :=
  W854.SingleRank18.point 143307 1866030 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30171047 : Nat.primeCounting' 30171047 = 1867832 :=
  W854.SingleRank18.point 143315 1866031 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30171463 : Nat.primeCounting' 30171463 = 1867858 :=
  W854.SingleRank18.point 143523 1866057 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30171479 : Nat.primeCounting' 30171479 = 1867860 :=
  W854.SingleRank18.point 143531 1866059 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30171911 : Nat.primeCounting' 30171911 = 1867883 :=
  W854.SingleRank18.point 143747 1866082 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30171927 : Nat.primeCounting' 30171927 = 1867884 :=
  W854.SingleRank18.point 143755 1866083 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30172295 : Nat.primeCounting' 30172295 = 1867910 :=
  W854.SingleRank18.point 143939 1866109 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30172311 : Nat.primeCounting' 30172311 = 1867912 :=
  W854.SingleRank18.point 143947 1866111 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30172727 : Nat.primeCounting' 30172727 = 1867938 :=
  W854.SingleRank18.point 144155 1866137 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30172743 : Nat.primeCounting' 30172743 = 1867940 :=
  W854.SingleRank18.point 144163 1866139 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30173175 : Nat.primeCounting' 30173175 = 1867954 :=
  W854.SingleRank18.point 144379 1866153 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30173191 : Nat.primeCounting' 30173191 = 1867956 :=
  W854.SingleRank18.point 144387 1866155 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30173447 : Nat.primeCounting' 30173447 = 1867971 :=
  W854.SingleRank18.point 144515 1866170 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30173463 : Nat.primeCounting' 30173463 = 1867972 :=
  W854.SingleRank18.point 144523 1866171 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30173703 : Nat.primeCounting' 30173703 = 1867989 :=
  W854.SingleRank18.point 144643 1866188 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30173719 : Nat.primeCounting' 30173719 = 1867990 :=
  W854.SingleRank18.point 144651 1866189 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30173991 : Nat.primeCounting' 30173991 = 1868009 :=
  W854.SingleRank18.point 144787 1866208 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30174007 : Nat.primeCounting' 30174007 = 1868010 :=
  W854.SingleRank18.point 144795 1866209 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30174311 : Nat.primeCounting' 30174311 = 1868028 :=
  W854.SingleRank18.point 144947 1866227 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30174327 : Nat.primeCounting' 30174327 = 1868029 :=
  W854.SingleRank18.point 144955 1866228 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30174615 : Nat.primeCounting' 30174615 = 1868046 :=
  W854.SingleRank18.point 145099 1866245 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30174631 : Nat.primeCounting' 30174631 = 1868048 :=
  W854.SingleRank18.point 145107 1866247 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30174903 : Nat.primeCounting' 30174903 = 1868060 :=
  W854.SingleRank18.point 145243 1866259 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30174919 : Nat.primeCounting' 30174919 = 1868061 :=
  W854.SingleRank18.point 145251 1866260 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30175127 : Nat.primeCounting' 30175127 = 1868072 :=
  W854.SingleRank18.point 145355 1866271 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30175143 : Nat.primeCounting' 30175143 = 1868075 :=
  W854.SingleRank18.point 145363 1866274 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30175319 : Nat.primeCounting' 30175319 = 1868083 :=
  W854.SingleRank18.point 145451 1866282 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30175335 : Nat.primeCounting' 30175335 = 1868084 :=
  W854.SingleRank18.point 145459 1866283 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30175495 : Nat.primeCounting' 30175495 = 1868093 :=
  W854.SingleRank18.point 145539 1866292 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30175511 : Nat.primeCounting' 30175511 = 1868094 :=
  W854.SingleRank18.point 145547 1866293 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30175655 : Nat.primeCounting' 30175655 = 1868100 :=
  W854.SingleRank18.point 145619 1866299 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30175671 : Nat.primeCounting' 30175671 = 1868101 :=
  W854.SingleRank18.point 145627 1866300 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30175767 : Nat.primeCounting' 30175767 = 1868109 :=
  W854.SingleRank18.point 145675 1866308 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30175783 : Nat.primeCounting' 30175783 = 1868110 :=
  W854.SingleRank18.point 145683 1866309 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30175911 : Nat.primeCounting' 30175911 = 1868119 :=
  W854.SingleRank18.point 145747 1866318 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30175927 : Nat.primeCounting' 30175927 = 1868121 :=
  W854.SingleRank18.point 145755 1866320 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30176087 : Nat.primeCounting' 30176087 = 1868128 :=
  W854.SingleRank18.point 145835 1866327 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30176103 : Nat.primeCounting' 30176103 = 1868131 :=
  W854.SingleRank18.point 145843 1866330 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30176247 : Nat.primeCounting' 30176247 = 1868139 :=
  W854.SingleRank18.point 145915 1866338 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30176263 : Nat.primeCounting' 30176263 = 1868141 :=
  W854.SingleRank18.point 145923 1866340 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30176407 : Nat.primeCounting' 30176407 = 1868148 :=
  W854.SingleRank18.point 145995 1866347 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30176423 : Nat.primeCounting' 30176423 = 1868151 :=
  W854.SingleRank18.point 146003 1866350 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30176535 : Nat.primeCounting' 30176535 = 1868157 :=
  W854.SingleRank18.point 146059 1866356 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30176551 : Nat.primeCounting' 30176551 = 1868159 :=
  W854.SingleRank18.point 146067 1866358 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30176679 : Nat.primeCounting' 30176679 = 1868167 :=
  W854.SingleRank18.point 146131 1866366 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30176695 : Nat.primeCounting' 30176695 = 1868169 :=
  W854.SingleRank18.point 146139 1866368 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30176839 : Nat.primeCounting' 30176839 = 1868178 :=
  W854.SingleRank18.point 146211 1866377 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30176855 : Nat.primeCounting' 30176855 = 1868179 :=
  W854.SingleRank18.point 146219 1866378 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30177015 : Nat.primeCounting' 30177015 = 1868185 :=
  W854.SingleRank18.point 146299 1866384 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30177031 : Nat.primeCounting' 30177031 = 1868186 :=
  W854.SingleRank18.point 146307 1866385 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30177127 : Nat.primeCounting' 30177127 = 1868192 :=
  W854.SingleRank18.point 146355 1866391 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30177143 : Nat.primeCounting' 30177143 = 1868193 :=
  W854.SingleRank18.point 146363 1866392 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30177239 : Nat.primeCounting' 30177239 = 1868197 :=
  W854.SingleRank18.point 146411 1866396 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30177255 : Nat.primeCounting' 30177255 = 1868199 :=
  W854.SingleRank18.point 146419 1866398 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30177335 : Nat.primeCounting' 30177335 = 1868202 :=
  W854.SingleRank18.point 146459 1866401 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30177351 : Nat.primeCounting' 30177351 = 1868204 :=
  W854.SingleRank18.point 146467 1866403 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30177415 : Nat.primeCounting' 30177415 = 1868206 :=
  W854.SingleRank18.point 146499 1866405 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30177431 : Nat.primeCounting' 30177431 = 1868208 :=
  W854.SingleRank18.point 146507 1866407 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30177463 : Nat.primeCounting' 30177463 = 1868211 :=
  W854.SingleRank18.point 146523 1866410 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30177479 : Nat.primeCounting' 30177479 = 1868214 :=
  W854.SingleRank18.point 146531 1866413 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30177575 : Nat.primeCounting' 30177575 = 1868223 :=
  W854.SingleRank18.point 146579 1866422 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30177591 : Nat.primeCounting' 30177591 = 1868225 :=
  W854.SingleRank18.point 146587 1866424 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30177751 : Nat.primeCounting' 30177751 = 1868234 :=
  W854.SingleRank18.point 146667 1866433 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30177767 : Nat.primeCounting' 30177767 = 1868235 :=
  W854.SingleRank18.point 146675 1866434 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30177911 : Nat.primeCounting' 30177911 = 1868241 :=
  W854.SingleRank18.point 146747 1866440 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30177927 : Nat.primeCounting' 30177927 = 1868243 :=
  W854.SingleRank18.point 146755 1866442 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30178023 : Nat.primeCounting' 30178023 = 1868249 :=
  W854.SingleRank18.point 146803 1866448 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30178039 : Nat.primeCounting' 30178039 = 1868250 :=
  W854.SingleRank18.point 146811 1866449 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30178151 : Nat.primeCounting' 30178151 = 1868252 :=
  W854.SingleRank18.point 146867 1866451 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30178167 : Nat.primeCounting' 30178167 = 1868254 :=
  W854.SingleRank18.point 146875 1866453 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30178199 : Nat.primeCounting' 30178199 = 1868255 :=
  W854.SingleRank18.point 146891 1866454 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30178215 : Nat.primeCounting' 30178215 = 1868256 :=
  W854.SingleRank18.point 146899 1866455 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30178247 : Nat.primeCounting' 30178247 = 1868257 :=
  W854.SingleRank18.point 146915 1866456 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30178263 : Nat.primeCounting' 30178263 = 1868259 :=
  W854.SingleRank18.point 146923 1866458 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30178295 : Nat.primeCounting' 30178295 = 1868259 :=
  W854.SingleRank18.point 146939 1866458 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30178311 : Nat.primeCounting' 30178311 = 1868261 :=
  W854.SingleRank18.point 146947 1866460 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30178327 : Nat.primeCounting' 30178327 = 1868262 :=
  W854.SingleRank18.point 146955 1866461 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30178343 : Nat.primeCounting' 30178343 = 1868263 :=
  W854.SingleRank18.point 146963 1866462 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30178359 : Nat.primeCounting' 30178359 = 1868263 :=
  W854.SingleRank18.point 146971 1866462 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30178375 : Nat.primeCounting' 30178375 = 1868265 :=
  W854.SingleRank18.point 146979 1866464 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30178391 : Nat.primeCounting' 30178391 = 1868265 :=
  W854.SingleRank18.point 146987 1866464 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30178407 : Nat.primeCounting' 30178407 = 1868267 :=
  W854.SingleRank18.point 146995 1866466 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30178423 : Nat.primeCounting' 30178423 = 1868268 :=
  W854.SingleRank18.point 147003 1866467 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30178439 : Nat.primeCounting' 30178439 = 1868270 :=
  W854.SingleRank18.point 147011 1866469 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30178455 : Nat.primeCounting' 30178455 = 1868271 :=
  W854.SingleRank18.point 147019 1866470 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30178471 : Nat.primeCounting' 30178471 = 1868273 :=
  W854.SingleRank18.point 147027 1866472 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30178519 : Nat.primeCounting' 30178519 = 1868277 :=
  W854.SingleRank18.point 147051 1866476 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30178535 : Nat.primeCounting' 30178535 = 1868279 :=
  W854.SingleRank18.point 147059 1866478 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30178599 : Nat.primeCounting' 30178599 = 1868283 :=
  W854.SingleRank18.point 147091 1866482 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30178615 : Nat.primeCounting' 30178615 = 1868285 :=
  W854.SingleRank18.point 147099 1866484 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30178695 : Nat.primeCounting' 30178695 = 1868290 :=
  W854.SingleRank18.point 147139 1866489 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30178711 : Nat.primeCounting' 30178711 = 1868291 :=
  W854.SingleRank18.point 147147 1866490 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30178807 : Nat.primeCounting' 30178807 = 1868297 :=
  W854.SingleRank18.point 147195 1866496 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30178823 : Nat.primeCounting' 30178823 = 1868298 :=
  W854.SingleRank18.point 147203 1866497 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30178919 : Nat.primeCounting' 30178919 = 1868302 :=
  W854.SingleRank18.point 147251 1866501 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30178935 : Nat.primeCounting' 30178935 = 1868304 :=
  W854.SingleRank18.point 147259 1866503 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30178999 : Nat.primeCounting' 30178999 = 1868307 :=
  W854.SingleRank18.point 147291 1866506 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30179015 : Nat.primeCounting' 30179015 = 1868308 :=
  W854.SingleRank18.point 147299 1866507 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30179079 : Nat.primeCounting' 30179079 = 1868309 :=
  W854.SingleRank18.point 147331 1866508 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30179095 : Nat.primeCounting' 30179095 = 1868310 :=
  W854.SingleRank18.point 147339 1866509 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30179111 : Nat.primeCounting' 30179111 = 1868310 :=
  W854.SingleRank18.point 147347 1866509 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30179127 : Nat.primeCounting' 30179127 = 1868312 :=
  W854.SingleRank18.point 147355 1866511 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30179143 : Nat.primeCounting' 30179143 = 1868313 :=
  W854.SingleRank18.point 147363 1866512 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30179159 : Nat.primeCounting' 30179159 = 1868315 :=
  W854.SingleRank18.point 147371 1866514 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30179175 : Nat.primeCounting' 30179175 = 1868317 :=
  W854.SingleRank18.point 147379 1866516 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30179207 : Nat.primeCounting' 30179207 = 1868318 :=
  W854.SingleRank18.point 147395 1866517 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30179223 : Nat.primeCounting' 30179223 = 1868319 :=
  W854.SingleRank18.point 147403 1866518 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30179255 : Nat.primeCounting' 30179255 = 1868319 :=
  W854.SingleRank18.point 147419 1866518 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30179271 : Nat.primeCounting' 30179271 = 1868320 :=
  W854.SingleRank18.point 147427 1866519 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30179287 : Nat.primeCounting' 30179287 = 1868321 :=
  W854.SingleRank18.point 147435 1866520 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30179303 : Nat.primeCounting' 30179303 = 1868321 :=
  W854.SingleRank18.point 147443 1866520 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30222745 : Nat.primeCounting' 30222745 = 1870862 :=
  W854.SingleRank18.point 169164 1869061 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30222763 : Nat.primeCounting' 30222763 = 1870863 :=
  W854.SingleRank18.point 169173 1869062 W854.SingleRank18.boundary57 checked0_57.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_63 : List (ℕ × ℕ) := [(131028,2046753),(131037,2046754)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_63 : PLift (W854.SingleRank18.Checked 16515072 2031598 offsets0_63) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q33292201 : Nat.primeCounting' 33292201 = 2048554 :=
  W854.SingleRank18.point 131028 2046753 W854.SingleRank18.boundary63 checked0_63.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q33292218 : Nat.primeCounting' 33292218 = 2048555 :=
  W854.SingleRank18.point 131037 2046754 W854.SingleRank18.boundary63 checked0_63.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_66 : List (ℕ × ℕ) := [(66731,2129777),(66741,2129779)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_66 : PLift (W854.SingleRank18.Checked 17301504 2122171 offsets0_66) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q34736471 : Nat.primeCounting' 34736471 = 2131578 :=
  W854.SingleRank18.point 66731 2129777 W854.SingleRank18.boundary66 checked0_66.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q34736490 : Nat.primeCounting' 34736490 = 2131580 :=
  W854.SingleRank18.point 66741 2129779 W854.SingleRank18.boundary66 checked0_66.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_69 : List (ℕ × ℕ) := [(128939,2227401),(128947,2227404),(215070,2237310),(215079,2237312)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_69 : PLift (W854.SingleRank18.Checked 18087936 2212554 offsets0_69) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q36433750 : Nat.primeCounting' 36433750 = 2229202 :=
  W854.SingleRank18.point 128939 2227401 W854.SingleRank18.boundary69 checked0_69.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q36433767 : Nat.primeCounting' 36433767 = 2229205 :=
  W854.SingleRank18.point 128947 2227404 W854.SingleRank18.boundary69 checked0_69.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q36606013 : Nat.primeCounting' 36606013 = 2239111 :=
  W854.SingleRank18.point 215070 2237310 W854.SingleRank18.boundary69 checked0_69.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q36606031 : Nat.primeCounting' 36606031 = 2239113 :=
  W854.SingleRank18.point 215079 2237312 W854.SingleRank18.boundary69 checked0_69.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_75 : List (ℕ × ℕ) := [(91583,2403577),(91591,2403579)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_75 : PLift (W854.SingleRank18.Checked 19660800 2393089 offsets0_75) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q39504766 : Nat.primeCounting' 39504766 = 2405378 :=
  W854.SingleRank18.point 91583 2403577 W854.SingleRank18.boundary75 checked0_75.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q39504783 : Nat.primeCounting' 39504783 = 2405380 :=
  W854.SingleRank18.point 91591 2403579 W854.SingleRank18.boundary75 checked0_75.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_81 : List (ℕ × ℕ) := [(16223,2574381),(16232,2574383)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_81 : PLift (W854.SingleRank18.Checked 21233664 2572496 offsets0_81) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q42499775 : Nat.primeCounting' 42499775 = 2576182 :=
  W854.SingleRank18.point 16223 2574381 W854.SingleRank18.boundary81 checked0_81.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q42499792 : Nat.primeCounting' 42499792 = 2576184 :=
  W854.SingleRank18.point 16232 2574383 W854.SingleRank18.boundary81 checked0_81.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_82 : List (ℕ × ℕ) := [(121448,2616075),(121457,2616076)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_82 : PLift (W854.SingleRank18.Checked 21495808 2602252 offsets0_82) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q43234513 : Nat.primeCounting' 43234513 = 2617876 :=
  W854.SingleRank18.point 121448 2616075 W854.SingleRank18.boundary82 checked0_82.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q43234531 : Nat.primeCounting' 43234531 = 2617877 :=
  W854.SingleRank18.point 121457 2616076 W854.SingleRank18.boundary82 checked0_82.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_85 : List (ℕ × ℕ) := [(94091,2702348),(94101,2702352)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_85 : PLift (W854.SingleRank18.Checked 22282240 2691592 offsets0_85) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q44752663 : Nat.primeCounting' 44752663 = 2704149 :=
  W854.SingleRank18.point 94091 2702348 W854.SingleRank18.boundary85 checked0_85.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q44752682 : Nat.primeCounting' 44752682 = 2704153 :=
  W854.SingleRank18.point 94101 2702352 W854.SingleRank18.boundary85 checked0_85.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_86 : List (ℕ × ℕ) := [(157329,2739391),(157337,2739392)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_86 : PLift (W854.SingleRank18.Checked 22544384 2721461 offsets0_86) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q45403426 : Nat.primeCounting' 45403426 = 2741192 :=
  W854.SingleRank18.point 157329 2739391 W854.SingleRank18.boundary86 checked0_86.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q45403443 : Nat.primeCounting' 45403443 = 2741193 :=
  W854.SingleRank18.point 157337 2739392 W854.SingleRank18.boundary86 checked0_86.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_91 : List (ℕ × ℕ) := [(249194,2898095),(249202,2898097)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_91 : PLift (W854.SingleRank18.Checked 23855104 2869969 offsets0_91) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q48208596 : Nat.primeCounting' 48208596 = 2899896 :=
  W854.SingleRank18.point 249194 2898095 W854.SingleRank18.boundary91 checked0_91.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q48208613 : Nat.primeCounting' 48208613 = 2899898 :=
  W854.SingleRank18.point 249202 2898097 W854.SingleRank18.boundary91 checked0_91.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_95 : List (ℕ × ℕ) := [(122452,3002253),(122461,3002254)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_95 : PLift (W854.SingleRank18.Checked 24903680 2988434 offsets0_95) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q50052265 : Nat.primeCounting' 50052265 = 3004054 :=
  W854.SingleRank18.point 122452 3002253 W854.SingleRank18.boundary95 checked0_95.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q50052283 : Nat.primeCounting' 50052283 = 3004055 :=
  W854.SingleRank18.point 122461 3002254 W854.SingleRank18.boundary95 checked0_95.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_97 : List (ℕ × ℕ) := [(25322,3050449),(25331,3050451)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_97 : PLift (W854.SingleRank18.Checked 25427968 3047624 offsets0_97) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q50906581 : Nat.primeCounting' 50906581 = 3052250 :=
  W854.SingleRank18.point 25322 3050449 W854.SingleRank18.boundary97 checked0_97.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q50906598 : Nat.primeCounting' 50906598 = 3052252 :=
  W854.SingleRank18.point 25331 3050451 W854.SingleRank18.boundary97 checked0_97.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_102 : List (ℕ × ℕ) := [(9603,3196137),(9611,3196139)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_102 : PLift (W854.SingleRank18.Checked 26738688 3195076 offsets0_102) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q53496582 : Nat.primeCounting' 53496582 = 3197938 :=
  W854.SingleRank18.point 9603 3196137 W854.SingleRank18.boundary102 checked0_102.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q53496599 : Nat.primeCounting' 53496599 = 3197940 :=
  W854.SingleRank18.point 9611 3196139 W854.SingleRank18.boundary102 checked0_102.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_106 : List (ℕ × ℕ) := [(28492,3315815),(28501,3315816),(199383,3335004),(199392,3335005)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_106 : PLift (W854.SingleRank18.Checked 27787264 3312606 offsets0_106) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q55631512 : Nat.primeCounting' 55631512 = 3317616 :=
  W854.SingleRank18.point 28492 3315815 W854.SingleRank18.boundary106 checked0_106.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q55631531 : Nat.primeCounting' 55631531 = 3317617 :=
  W854.SingleRank18.point 28501 3315816 W854.SingleRank18.boundary106 checked0_106.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q55973295 : Nat.primeCounting' 55973295 = 3336805 :=
  W854.SingleRank18.point 199383 3335004 W854.SingleRank18.boundary106 checked0_106.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q55973312 : Nat.primeCounting' 55973312 = 3336806 :=
  W854.SingleRank18.point 199392 3335005 W854.SingleRank18.boundary106 checked0_106.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_108 : List (ℕ × ℕ) := [(190182,3392830),(190191,3392831)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_108 : PLift (W854.SingleRank18.Checked 28311552 3371442 offsets0_108) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q57003469 : Nat.primeCounting' 57003469 = 3394631 :=
  W854.SingleRank18.point 190182 3392830 W854.SingleRank18.boundary108 checked0_108.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q57003487 : Nat.primeCounting' 57003487 = 3394632 :=
  W854.SingleRank18.point 190191 3392831 W854.SingleRank18.boundary108 checked0_108.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_111 : List (ℕ × ℕ) := [(69024,3467231),(69033,3467232)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_111 : PLift (W854.SingleRank18.Checked 29097984 3459502 offsets0_111) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q58334017 : Nat.primeCounting' 58334017 = 3469032 :=
  W854.SingleRank18.point 69024 3467231 W854.SingleRank18.boundary111 checked0_111.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q58334034 : Nat.primeCounting' 58334034 = 3469033 :=
  W854.SingleRank18.point 69033 3467232 W854.SingleRank18.boundary111 checked0_111.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_115 : List (ℕ × ℕ) := [(144378,3592774),(144386,3592776)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_115 : PLift (W854.SingleRank18.Checked 30146560 3576635 offsets0_115) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q60581876 : Nat.primeCounting' 60581876 = 3594575 :=
  W854.SingleRank18.point 144378 3592774 W854.SingleRank18.boundary115 checked0_115.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q60581893 : Nat.primeCounting' 60581893 = 3594577 :=
  W854.SingleRank18.point 144386 3592776 W854.SingleRank18.boundary115 checked0_115.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_119 : List (ℕ × ℕ) := [(162926,3711671),(162934,3711673)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_119 : PLift (W854.SingleRank18.Checked 31195136 3693595 offsets0_119) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q62716124 : Nat.primeCounting' 62716124 = 3713472 :=
  W854.SingleRank18.point 162926 3711671 W854.SingleRank18.boundary119 checked0_119.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q62716141 : Nat.primeCounting' 62716141 = 3713474 :=
  W854.SingleRank18.point 162934 3711673 W854.SingleRank18.boundary119 checked0_119.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_122 : List (ℕ × ℕ) := [(35359,3785141),(35368,3785143)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_122 : PLift (W854.SingleRank18.Checked 31981568 3781239 offsets0_122) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64033855 : Nat.primeCounting' 64033855 = 3786942 :=
  W854.SingleRank18.point 35359 3785141 W854.SingleRank18.boundary122 checked0_122.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64033873 : Nat.primeCounting' 64033873 = 3786944 :=
  W854.SingleRank18.point 35368 3785143 W854.SingleRank18.boundary122 checked0_122.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_123 : List (ℕ × ℕ) := [(124966,3824176),(124974,3824177)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_123 : PLift (W854.SingleRank18.Checked 32243712 3810377 offsets0_123) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64737356 : Nat.primeCounting' 64737356 = 3825977 :=
  W854.SingleRank18.point 124966 3824176 W854.SingleRank18.boundary123 checked0_123.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64737373 : Nat.primeCounting' 64737373 = 3825978 :=
  W854.SingleRank18.point 124974 3824177 W854.SingleRank18.boundary123 checked0_123.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_127 : List (ℕ × ℕ) := [(32682,3930560),(32691,3930562)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_127 : PLift (W854.SingleRank18.Checked 33292288 3926897 offsets0_127) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q66649941 : Nat.primeCounting' 66649941 = 3932361 :=
  W854.SingleRank18.point 32682 3930560 W854.SingleRank18.boundary127 checked0_127.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q66649958 : Nat.primeCounting' 66649958 = 3932363 :=
  W854.SingleRank18.point 32691 3930562 W854.SingleRank18.boundary127 checked0_127.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_128 : List (ℕ × ℕ) := [(89251,3965935),(89260,3965937)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_128 : PLift (W854.SingleRank18.Checked 33554432 3956008 offsets0_128) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67287366 : Nat.primeCounting' 67287366 = 3967736 :=
  W854.SingleRank18.point 89251 3965935 W854.SingleRank18.boundary128 checked0_128.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67287385 : Nat.primeCounting' 67287385 = 3967738 :=
  W854.SingleRank18.point 89260 3965937 W854.SingleRank18.boundary128 checked0_128.down

end W854.BasinRanks

#print axioms W854.BasinRanks.q67287385
