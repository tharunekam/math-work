import Case10Data

namespace Fleet687.Component.Case10
open Fleet687.Component
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def cert1671 : Certificate := .cut 16847 (.residue 31 [.bands [(12343,12676,111),(12689,14282,488),(14293,15124,263),(15137,16304,366),(16316,16847,168)],.bands [(12343,13109,242),(13121,13232,35),(13243,13697,143),(13708,15647,608),(15658,16487,256),(16498,16847,111)],.bands [(12343,13172,262),(13183,13756,175),(13768,15062,404),(15073,16147,339),(16162,16847,213)],.bands [(12343,12709,116),(12721,13448,228),(13462,14999,479),(15011,15842,259),(15854,16424,177),(16438,16517,30),(16529,16847,101)],.bands [(12343,12491,50),(12503,12557,18),(12568,14537,608),(14548,16847,716)],.bands [(12344,12647,98),(12658,14138,457),(14149,15902,549),(15913,16847,291)],.bands [(12343,13271,288),(13282,14723,447),(14734,15503,244),(15514,16847,415)],.bands [(12343,15349,933),(15361,15812,139),(15823,16847,319)],.bands [(12343,13204,272),(13217,13669,140),(13681,16847,982)],.bands [(12343,15128,861),(15142,16847,533)],.bands [(12343,12497,52),(12508,12679,58),(12692,13616,288),(13627,14327,216),(14338,16217,585),(16228,16306,27),(16318,16847,167)],.bands [(12343,16153,1184),(16166,16847,211)],.bands [(12343,12527,60),(12538,13802,391),(13813,15107,403),(15118,15383,88),(15394,15413,8),(15424,15689,83),(15703,16034,108),(16046,16403,113),(16414,16717,96),(16729,16847,42)],.bands [(12343,12377,14),(12388,12842,145),(12853,14141,395),(14152,15754,501),(15766,15844,28),(15856,16592,230),(16603,16847,79)],.bands [(12343,15506,982),(15517,16349,261),(16361,16846,151)],.bands [(12343,14207,579),(14218,16532,715),(16543,16847,98)],.bands [(12343,13868,473),(13879,16007,665),(16019,16847,257)],.bands [(12343,12938,188),(12949,13187,79),(13199,16847,1129)],.bands [(12343,12692,112),(12704,13619,286),(13631,15482,575),(15493,16847,419)],.bands [(12343,12847,160),(12863,13591,231),(13603,14177,176),(14188,15019,261),(15031,16847,564)],.bands [(12343,13129,249),(13141,14614,453),(14626,14957,110),(14968,15424,143),(15436,15452,8),(15464,15544,28),(15556,16721,360),(16733,16847,41)],.bands [(12343,15109,858),(15121,16322,375),(16333,16847,161)],.bands [(12343,13037,218),(13049,16847,1174)],.bands [(12343,13753,440),(13766,14431,207),(14444,16847,749)],.bands [(12343,12542,67),(12554,16351,1178),(16363,16847,151)],.bands [(12343,13319,307),(13331,13444,39),(13457,14096,196),(14107,15734,511),(15748,16421,210),(16433,16847,133)],.bands [(12343,13411,333),(13423,14687,391),(14698,14996,96),(15007,15272,85),(15284,16637,422),(16648,16847,65)],.bands [(12343,12422,30),(12434,13382,295),(13393,15023,505),(15034,15332,97),(15343,16169,256),(16183,16847,209)],.bands [(12343,12886,171),(12898,15182,712),(15193,16574,429),(16586,16699,38),(16711,16847,45)],.bands [(12343,12853,161),(12868,13201,107),(13214,13666,142),(13679,16847,987)],.bands [(12343,15586,1004),(15601,16547,294),(16558,16847,93)]]) (.bands [(16858,17063,70),(17074,17687,200)])
theorem bounded1671 : Bounded primes 10 4423 domain1671 :=
  sound (cert := cert1671) (fuel := 3) (by decide +kernel)
#print axioms bounded1671

private def cert1672 : Certificate := .bands [(12343,12377,14),(12388,14957,827),(14968,16421,464),(16433,17687,405)]
theorem bounded1672 : Bounded primes 10 4423 domain1672 :=
  sound (cert := cert1672) (fuel := 1) (by decide +kernel)
#print axioms bounded1672

private def cert1674 : Certificate := .bands [(12343,13109,251)]
theorem bounded1674 : Bounded primes 10 4423 domain1674 :=
  sound (cert := cert1674) (fuel := 1) (by decide +kernel)
#print axioms bounded1674

private def cert1676 : Certificate := .bands [(13121,15107,618),(15118,15332,70),(15343,16147,248),(16162,16322,52),(16333,17687,420)]
theorem bounded1676 : Bounded primes 10 4423 domain1676 :=
  sound (cert := cert1676) (fuel := 1) (by decide +kernel)
#print axioms bounded1676

private def cert1677 : Certificate := .bands [(13121,15019,588),(15031,15452,133),(15464,15482,8),(15493,17366,579),(17377,17539,52),(17551,17687,46)]
theorem bounded1677 : Bounded primes 10 4423 domain1677 :=
  sound (cert := cert1677) (fuel := 1) (by decide +kernel)
#print axioms bounded1677

private def cert1678 : Certificate := .bands [(13121,15217,651),(15229,16034,248),(16046,16699,203),(16711,17687,305)]
theorem bounded1678 : Bounded primes 10 4423 domain1678 :=
  sound (cert := cert1678) (fuel := 1) (by decide +kernel)
#print axioms bounded1678

private def cert1679 : Certificate := .bands [(13121,13799,212),(13813,14207,125),(14218,17687,1073)]
theorem bounded1679 : Bounded primes 10 4423 domain1679 :=
  sound (cert := cert1679) (fuel := 1) (by decide +kernel)
#print axioms bounded1679

private def cert1680 : Certificate := .bands [(13121,16007,891),(16019,16847,260),(16858,17687,258)]
theorem bounded1680 : Bounded primes 10 4423 domain1680 :=
  sound (cert := cert1680) (fuel := 1) (by decide +kernel)
#print axioms bounded1680

private def cert1681 : Certificate := .bands [(13121,14177,324),(14188,16351,670),(16363,16997,200),(17008,17687,211)]
theorem bounded1681 : Bounded primes 10 4423 domain1681 :=
  sound (cert := cert1681) (fuel := 1) (by decide +kernel)
#print axioms bounded1681

private def cert1682 : Certificate := .bands [(13121,14327,369),(14338,14996,211),(15007,17372,728),(17383,17687,96)]
theorem bounded1682 : Bounded primes 10 4423 domain1682 :=
  sound (cert := cert1682) (fuel := 1) (by decide +kernel)
#print axioms bounded1682

private def cert1683 : Certificate := .bands [(13121,15544,747),(15556,17492,602),(17503,17687,58)]
theorem bounded1683 : Bounded primes 10 4423 domain1683 :=
  sound (cert := cert1683) (fuel := 1) (by decide +kernel)
#print axioms bounded1683

private def cert1684 : Certificate := .bands [(13121,16304,981),(16316,16532,69),(16543,17404,270),(17417,17687,90)]
theorem bounded1684 : Bounded primes 10 4423 domain1684 :=
  sound (cert := cert1684) (fuel := 1) (by decide +kernel)
#print axioms bounded1684

private def cert1685 : Certificate := .bands [(13121,13201,27),(13214,15023,560),(15034,15109,26),(15121,15692,179),(15703,16153,141),(16166,16246,29),(16259,16909,204),(16921,17114,63),(17128,17687,177)]
theorem bounded1685 : Bounded primes 10 4423 domain1685 :=
  sound (cert := cert1685) (fuel := 1) (by decide +kernel)
#print axioms bounded1685

private def cert1686 : Certificate := .bands [(13121,13666,168),(13679,13753,27),(13766,15842,647),(15854,16421,174),(16433,16592,54),(16603,17203,186),(17216,17663,144),(17674,17687,6)]
theorem bounded1686 : Bounded primes 10 4423 domain1686 :=
  sound (cert := cert1686) (fuel := 1) (by decide +kernel)
#print axioms bounded1686

private def cert1687 : Certificate := .bands [(13121,13172,18),(13183,13868,213),(13879,14011,45),(14023,15349,417),(15361,17177,559),(17188,17522,110),(17533,17687,50)]
theorem bounded1687 : Bounded primes 10 4423 domain1687 :=
  sound (cert := cert1687) (fuel := 1) (by decide +kernel)
#print axioms bounded1687

private def cert1688 : Certificate := .bands [(13121,14824,527),(14836,15812,304),(15824,16217,122),(16228,17687,456)]
theorem bounded1688 : Bounded primes 10 4423 domain1688 :=
  sound (cert := cert1688) (fuel := 1) (by decide +kernel)
#print axioms bounded1688

private def cert1689 : Certificate := .bands [(13124,13928,251),(13939,17687,1156)]
theorem bounded1689 : Bounded primes 10 4423 domain1689 :=
  sound (cert := cert1689) (fuel := 1) (by decide +kernel)
#print axioms bounded1689

private def cert1690 : Certificate := .bands [(13121,14537,438),(14548,14999,144),(15011,15754,230),(15766,17687,596)]
theorem bounded1690 : Bounded primes 10 4423 domain1690 :=
  sound (cert := cert1690) (fuel := 1) (by decide +kernel)
#print axioms bounded1690

private def cert1691 : Certificate := .bands [(13121,13697,179),(13708,14687,305),(14698,17687,925)]
theorem bounded1691 : Bounded primes 10 4423 domain1691 :=
  sound (cert := cert1691) (fuel := 1) (by decide +kernel)
#print axioms bounded1691

private def cert1692 : Certificate := .bands [(13121,16976,1191),(16988,17063,25),(17074,17687,192)]
theorem bounded1692 : Bounded primes 10 4423 domain1692 :=
  sound (cert := cert1692) (fuel := 1) (by decide +kernel)
#print axioms bounded1692

private def cert1693 : Certificate := .bands [(13121,15062,604),(15073,17408,720),(17419,17687,86)]
theorem bounded1693 : Bounded primes 10 4423 domain1693 :=
  sound (cert := cert1693) (fuel := 1) (by decide +kernel)
#print axioms bounded1693

private def cert1694 : Certificate := .bands [(13121,13616,153),(13627,14138,158),(14149,16306,669),(16318,17119,252),(17131,17687,174)]
theorem bounded1694 : Bounded primes 10 4423 domain1694 :=
  sound (cert := cert1694) (fuel := 1) (by decide +kernel)
#print axioms bounded1694

private def cert1695 : Certificate := .bands [(13121,13204,27),(13217,13382,55),(13393,13499,35),(13511,15586,643),(15601,16249,204),(16262,16424,51),(16438,17207,241),(17218,17687,149)]
theorem bounded1695 : Bounded primes 10 4423 domain1695 :=
  sound (cert := cert1695) (fuel := 1) (by decide +kernel)
#print axioms bounded1695

private def cert1696 : Certificate := .bands [(13121,13411,92),(13423,13669,79),(13681,13756,26),(13768,15182,446),(15193,15413,71),(15424,15503,24),(15514,15844,107),(15856,17326,454),(17338,17687,109)]
theorem bounded1696 : Bounded primes 10 4423 domain1696 :=
  sound (cert := cert1696) (fuel := 1) (by decide +kernel)
#print axioms bounded1696

private def cert1697 : Certificate := .bands [(13121,13271,45),(13282,13444,54),(13456,15214,548),(15227,16487,389),(16498,17687,369)]
theorem bounded1697 : Bounded primes 10 4423 domain1697 :=
  sound (cert := cert1697) (fuel := 1) (by decide +kernel)
#print axioms bounded1697

private def cert1699 : Certificate := .bands [(13121,14282,343),(14293,16304,611),(16316,16949,196),(16963,16981,8),(16994,17539,163),(17551,17687,44)]
theorem bounded1699 : Bounded primes 10 4423 domain1699 :=
  sound (cert := cert1699) (fuel := 1) (by decide +kernel)
#print axioms bounded1699

private def cert1700 : Certificate := .bands [(13121,13697,172),(13708,16487,835),(16498,17663,354),(17674,17687,5)]
theorem bounded1700 : Bounded primes 10 4423 domain1700 :=
  sound (cert := cert1700) (fuel := 1) (by decide +kernel)
#print axioms bounded1700

private def cert1701 : Certificate := .bands [(13121,13172,18),(13183,13756,171),(13771,15062,390),(15076,16147,328),(16162,17203,311),(17216,17687,147)]
theorem bounded1701 : Bounded primes 10 4423 domain1701 :=
  sound (cert := cert1701) (fuel := 1) (by decide +kernel)
#print axioms bounded1701

private def cert1702 : Certificate := .bands [(13121,14999,564),(15011,15034,8),(15046,15842,246),(15854,16424,166),(16438,16517,30),(16529,16862,103),(16873,17687,243)]
theorem bounded1702 : Bounded primes 10 4423 domain1702 :=
  sound (cert := cert1702) (fuel := 1) (by decide +kernel)
#print axioms bounded1702

private def cert1703 : Certificate := .bands [(13121,13238,33),(13249,14537,386),(14548,17326,838),(17338,17687,104)]
theorem bounded1703 : Bounded primes 10 4423 domain1703 :=
  sound (cert := cert1703) (fuel := 1) (by decide +kernel)
#print axioms bounded1703

private def cert1704 : Certificate := .bands [(13121,14138,305),(14149,16246,635),(16259,17177,275),(17188,17687,153)]
theorem bounded1704 : Bounded primes 10 4423 domain1704 :=
  sound (cert := cert1704) (fuel := 1) (by decide +kernel)
#print axioms bounded1704

private def cert1705 : Certificate := .bands [(13121,13271,44),(13282,14011,221),(14023,14723,214),(14734,15217,152),(15229,15503,84),(15514,17687,650)]
theorem bounded1705 : Bounded primes 10 4423 domain1705 :=
  sound (cert := cert1705) (fuel := 1) (by decide +kernel)
#print axioms bounded1705

private def cert1706 : Certificate := .bands [(13121,13766,189),(13777,15349,479),(15361,15812,140),(15824,17114,386),(17128,17687,169)]
theorem bounded1706 : Bounded primes 10 4423 domain1706 :=
  sound (cert := cert1706) (fuel := 1) (by decide +kernel)
#print axioms bounded1706

private def cert1707 : Certificate := .bands [(13124,13204,25),(13219,13669,136),(13682,16372,809),(16384,17687,393)]
theorem bounded1707 : Bounded primes 10 4423 domain1707 :=
  sound (cert := cert1707) (fuel := 1) (by decide +kernel)
#print axioms bounded1707

private def cert1708 : Certificate := .bands [(13121,14078,286),(14089,16804,821),(16816,17687,260)]
theorem bounded1708 : Bounded primes 10 4423 domain1708 :=
  sound (cert := cert1708) (fuel := 1) (by decide +kernel)
#print axioms bounded1708

private def cert1709 : Certificate := .bands [(13121,13151,12),(13163,13616,138),(13627,14327,210),(14338,15908,479),(15919,16217,89),(16228,16306,26),(16318,17492,355),(17503,17687,55)]
theorem bounded1709 : Bounded primes 10 4423 domain1709 :=
  sound (cert := cert1709) (fuel := 1) (by decide +kernel)
#print axioms bounded1709

private def cert1710 : Certificate := .bands [(13121,15038,577),(15052,16153,340),(16166,16997,250),(17008,17207,60),(17218,17687,143)]
theorem bounded1710 : Bounded primes 10 4423 domain1710 :=
  sound (cert := cert1710) (fuel := 1) (by decide +kernel)
#print axioms bounded1710

private def cert1711 : Certificate := .bands [(13121,13241,34),(13252,13799,169),(13813,14111,91),(14122,15107,301),(15118,15413,94),(15424,15692,83),(15703,16034,103),(16046,16403,107),(16414,17366,288),(17377,17522,47),(17533,17687,47)]
theorem bounded1711 : Bounded primes 10 4423 domain1711 :=
  sound (cert := cert1711) (fuel := 1) (by decide +kernel)
#print axioms bounded1711

private def cert1712 : Certificate := .bands [(13121,13214,27),(13226,14141,276),(14152,14824,210),(14836,15754,281),(15766,15844,28),(15857,16592,219),(16603,17687,328)]
theorem bounded1712 : Bounded primes 10 4423 domain1712 :=
  sound (cert := cert1712) (fuel := 1) (by decide +kernel)
#print axioms bounded1712

private def cert1713 : Certificate := .bands [(13121,13928,240),(13939,15506,473),(15517,16348,252),(16361,16811,138),(16823,17687,261)]
theorem bounded1713 : Bounded primes 10 4423 domain1713 :=
  sound (cert := cert1713) (fuel := 1) (by decide +kernel)
#print axioms bounded1713

private def cert1714 : Certificate := .bands [(13121,14207,324),(14218,16249,614),(16264,16532,81),(16543,17687,346)]
theorem bounded1714 : Bounded primes 10 4423 domain1714 :=
  sound (cert := cert1714) (fuel := 1) (by decide +kernel)
#print axioms bounded1714

private def cert1715 : Certificate := .bands [(13121,13868,223),(13879,16007,645),(16019,16376,106),(16388,17119,225),(17131,17687,166)]
theorem bounded1715 : Bounded primes 10 4423 domain1715 :=
  sound (cert := cert1715) (fuel := 1) (by decide +kernel)
#print axioms bounded1715

private def cert1716 : Certificate := .bands [(13121,13187,22),(13198,17372,1248),(17383,17404,10),(17417,17686,83)]
theorem bounded1716 : Bounded primes 10 4423 domain1716 :=
  sound (cert := cert1716) (fuel := 1) (by decide +kernel)
#print axioms bounded1716

private def cert1717 : Certificate := .bands [(13121,15482,707),(15493,17063,475),(17077,17687,182)]
theorem bounded1717 : Bounded primes 10 4423 domain1717 :=
  sound (cert := cert1717) (fuel := 1) (by decide +kernel)
#print axioms bounded1717

private def cert1718 : Certificate := .bands [(13121,13154,13),(13166,13499,99),(13511,13591,30),(13603,14177,168),(14188,14984,248),(14996,15019,8),(15031,17687,794)]
theorem bounded1718 : Bounded primes 10 4423 domain1718 :=
  sound (cert := cert1718) (fuel := 1) (by decide +kernel)
#print axioms bounded1718

private def cert1719 : Certificate := .bands [(13121,13129,5),(13141,13933,236),(13946,14956,310),(14968,15452,146),(15464,15544,27),(15556,16847,388),(16858,17687,247)]
theorem bounded1719 : Bounded primes 10 4423 domain1719 :=
  sound (cert := cert1719) (fuel := 1) (by decide +kernel)
#print axioms bounded1719

private def cert1720 : Certificate := .bands [(13121,15109,596),(15121,16322,364),(16333,16909,176),(16921,17687,229)]
theorem bounded1720 : Bounded primes 10 4423 domain1720 :=
  sound (cert := cert1720) (fuel := 1) (by decide +kernel)
#print axioms bounded1720

end Fleet687.Component.Case10
