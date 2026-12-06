import Case10Data

namespace Fleet687.Component.Case10
open Fleet687.Component
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def cert1619 : Certificate := .cut 12692 (.bands [(12238,12692,158)]) (.cut 17326 (.residue 41 [.bands [(12704,13444,249),(13456,14177,245),(14188,17326,1051)],.bands [(12704,14999,769),(15011,17326,777)],.bands [(12704,16351,1225),(16363,16847,162),(16859,17326,158)],.bands [(12704,16399,1237),(16411,17326,309)],.bands [(12704,13037,116),(13049,16931,1297),(16942,17326,131)],.bands [(12704,16112,1145),(16123,17326,401)],.bands [(12704,14431,575),(14444,17326,970)],.bands [(12704,13616,305),(13627,15332,581),(15343,17326,659)],.bands [(12704,13448,250),(13459,15791,786),(15802,17326,509)],.bands [(12704,13697,334),(13708,16322,886),(16333,17326,334)],.bands [(12704,14228,509),(14239,16571,786),(16582,17326,250)],.bands [(12704,14687,659),(14698,16403,581),(16414,17326,305)],.bands [(12704,15586,970),(15599,17326,575)],.bands [(12704,13907,401),(13918,17326,1145)],.bands [(12704,13088,131),(13099,16981,1297),(16993,17326,116)],.bands [(12704,13619,309),(13631,17326,1237)],.bands [(12704,13171,158),(13183,13667,162),(13679,17326,1225)],.bands [(12704,15019,777),(15031,17326,769)],.bands [(12704,15842,1051),(15853,16574,245),(16586,17326,249)],.bands [(12704,14117,473),(14128,17326,1072)],.bands [(12704,15881,1067),(15892,17326,481)],.bands [(12704,15062,785),(15073,17326,759)],.bands [(12704,13382,228),(13393,17326,1316)],.bands [(12704,14327,542),(14338,17326,1005)],.bands [(12704,16169,1162),(16183,16909,245),(16921,17324,138)],.bands [(12704,15023,777),(15038,17326,767)],.bands [(12704,13592,302),(13603,13669,21),(13681,17326,1222)],.bands [(12704,14207,503),(14218,14986,265),(14999,17326,778)],.bands [(12704,16217,1179),(16228,17081,285),(17092,17326,83)],.bands [(12704,14537,607),(14548,17326,934)],.bands [(12704,15482,934),(15493,17326,607)],.bands [(12704,12938,83),(12949,13802,285),(13813,17326,1179)],.bands [(12704,15031,778),(15044,15812,265),(15823,17326,503)],.bands [(12704,16349,1222),(16361,16427,21),(16438,17326,302)],.bands [(12704,14992,767),(15007,17326,777)],.bands [(12706,13109,138),(13121,13847,245),(13861,17326,1162)],.bands [(12704,15692,1005),(15703,17326,542)],.bands [(12704,16637,1316),(16648,17326,228)],.bands [(12704,14957,759),(14968,17326,785)],.bands [(12704,14138,481),(14149,17326,1067)],.bands [(12704,15902,1072),(15913,17326,473)]]) (.bands [(17338,17792,158)]))
theorem bounded1619 : Bounded primes 10 4423 domain1619 :=
  sound (cert := cert1619) (fuel := 4) (by decide +kernel)
#print axioms bounded1619

private def cert1620 : Certificate := .bands [(12238,14327,717),(14338,16322,684),(16333,16909,197),(16921,17792,303)]
theorem bounded1620 : Bounded primes 10 4423 domain1620 :=
  sound (cert := cert1620) (fuel := 1) (by decide +kernel)
#print axioms bounded1620

private def cert1622 : Certificate := .bands [(12238,12332,34)]
theorem bounded1622 : Bounded primes 10 4423 domain1622 :=
  sound (cert := cert1622) (fuel := 1) (by decide +kernel)
#print axioms bounded1622

private def cert1624 : Certificate := .bands [(12343,15332,984),(15343,17749,791),(17761,17792,12)]
theorem bounded1624 : Bounded primes 10 4423 domain1624 :=
  sound (cert := cert1624) (fuel := 1) (by decide +kernel)
#print axioms bounded1624

private def cert1625 : Certificate := .bands [(12343,12527,64),(12538,12692,55),(12704,13037,111),(13049,16532,1143),(16543,17522,323),(17533,17792,88)]
theorem bounded1625 : Bounded primes 10 4423 domain1625 :=
  sound (cert := cert1625) (fuel := 1) (by decide +kernel)
#print axioms bounded1625

private def cert1626 : Certificate := .bands [(12343,13382,349),(13393,17792,1443)]
theorem bounded1626 : Bounded primes 10 4423 domain1626 :=
  sound (cert := cert1626) (fuel := 1) (by decide +kernel)
#print axioms bounded1626

private def cert1627 : Certificate := .bands [(12343,12647,108),(12658,13616,316),(13627,14327,225),(14338,14996,225),(15007,15062,19),(15073,17792,894)]
theorem bounded1627 : Bounded primes 10 4423 domain1627 :=
  sound (cert := cert1627) (fuel := 1) (by decide +kernel)
#print axioms bounded1627

private def cert1628 : Certificate := .bands [(12343,13109,257),(13121,13591,160),(13603,13868,87),(13879,14141,88),(14152,15019,286),(15031,15503,158),(15514,17729,734),(17741,17792,18)]
theorem bounded1628 : Bounded primes 10 4423 domain1628 :=
  sound (cert := cert1628) (fuel := 1) (by decide +kernel)
#print axioms bounded1628

private def cert1631 : Certificate := .bands [(12343,14999,855),(15011,16034,328),(16046,16592,178),(16603,17687,351)]
theorem bounded1631 : Bounded primes 10 4423 domain1631 :=
  sound (cert := cert1631) (fuel := 1) (by decide +kernel)
#print axioms bounded1631

private def cert1632 : Certificate := .bands [(12343,12938,195),(12949,15349,769),(15361,16637,412),(16648,17687,335)]
theorem bounded1632 : Bounded primes 10 4423 domain1632 :=
  sound (cert := cert1632) (fuel := 1) (by decide +kernel)
#print axioms bounded1632

private def cert1633 : Certificate := .bands [(12344,13411,346),(13423,14141,231),(14152,17687,1130)]
theorem bounded1633 : Bounded primes 10 4423 domain1633 :=
  sound (cert := cert1633) (fuel := 1) (by decide +kernel)
#print axioms bounded1633

private def cert1634 : Certificate := .bands [(12343,12557,71),(12568,13201,209),(13214,15692,794),(15703,16981,412),(16994,17687,225)]
theorem bounded1634 : Bounded primes 10 4423 domain1634 :=
  sound (cert := cert1634) (fuel := 1) (by decide +kernel)
#print axioms bounded1634

private def cert1635 : Certificate := .bands [(12343,13802,471),(13813,15734,619),(15748,17326,506),(17338,17687,117)]
theorem bounded1635 : Bounded primes 10 4423 domain1635 :=
  sound (cert := cert1635) (fuel := 1) (by decide +kernel)
#print axioms bounded1635

private def cert1636 : Certificate := .bands [(12343,13669,432),(13681,17114,1097),(17128,17372,79),(17383,17687,104)]
theorem bounded1636 : Bounded primes 10 4423 domain1636 :=
  sound (cert := cert1636) (fuel := 1) (by decide +kernel)
#print axioms bounded1636

private def cert1637 : Certificate := .bands [(12343,12854,169),(12868,13756,289),(13768,17687,1254)]
theorem bounded1637 : Bounded primes 10 4423 domain1637 :=
  sound (cert := cert1637) (fuel := 1) (by decide +kernel)
#print axioms bounded1637

private def cert1638 : Certificate := .bands [(12343,15482,1006),(15493,16424,298),(16438,17203,247),(17216,17687,157)]
theorem bounded1638 : Bounded primes 10 4423 domain1638 :=
  sound (cert := cert1638) (fuel := 1) (by decide +kernel)
#print axioms bounded1638

private def cert1639 : Certificate := .bands [(12343,15182,910),(15193,17687,802)]
theorem bounded1639 : Bounded primes 10 4423 domain1639 :=
  sound (cert := cert1639) (fuel := 1) (by decide +kernel)
#print axioms bounded1639

private def cert1640 : Certificate := .bands [(12343,13591,405),(13603,14537,298),(14548,16304,564),(16316,17687,443)]
theorem bounded1640 : Bounded primes 10 4423 domain1640 :=
  sound (cert := cert1640) (fuel := 1) (by decide +kernel)
#print axioms bounded1640

private def cert1641 : Certificate := .bands [(12343,16169,1225),(16183,17687,488)]
theorem bounded1641 : Bounded primes 10 4423 domain1641 :=
  sound (cert := cert1641) (fuel := 1) (by decide +kernel)
#print axioms bounded1641

private def cert1642 : Certificate := .bands [(12343,12647,103),(12658,16349,1178),(16361,17687,428)]
theorem bounded1642 : Bounded primes 10 4423 domain1642 :=
  sound (cert := cert1642) (fuel := 1) (by decide +kernel)
#print axioms bounded1642

private def cert1643 : Certificate := .bands [(12343,12692,117),(12704,16217,1124),(16228,17687,471)]
theorem bounded1643 : Bounded primes 10 4423 domain1643 :=
  sound (cert := cert1643) (fuel := 1) (by decide +kernel)
#print axioms bounded1643

private def cert1644 : Certificate := .bands [(12343,13037,226),(13049,13204,53),(13217,14327,356),(14338,15272,306),(15284,17687,769)]
theorem bounded1644 : Bounded primes 10 4423 domain1644 :=
  sound (cert := cert1644) (fuel := 1) (by decide +kernel)
#print axioms bounded1644

private def cert1645 : Certificate := .bands [(12343,16517,1336),(16529,16997,152),(17008,17119,39),(17131,17686,182)]
theorem bounded1645 : Bounded primes 10 4423 domain1645 :=
  sound (cert := cert1645) (fuel := 1) (by decide +kernel)
#print axioms bounded1645

private def cert1646 : Certificate := .bands [(12343,13382,339),(13393,14282,281),(14293,17687,1090)]
theorem bounded1646 : Bounded primes 10 4423 domain1646 :=
  sound (cert := cert1646) (fuel := 1) (by decide +kernel)
#print axioms bounded1646

private def cert1647 : Certificate := .bands [(12343,15019,858),(15031,15107,27),(15118,16007,289),(16019,17207,382),(17218,17687,155)]
theorem bounded1647 : Bounded primes 10 4423 domain1647 :=
  sound (cert := cert1647) (fuel := 1) (by decide +kernel)
#print axioms bounded1647

private def cert1648 : Certificate := .cut 16909 (.residue 31 [.bands [(12343,14072,539),(14083,14159,27),(14171,14282,33),(14296,16304,630),(16316,16909,187)],.bands [(12343,13109,243),(13121,13697,179),(13708,16487,864),(16498,16909,130)],.bands [(12343,13172,262),(13183,13756,176),(13768,15062,401),(15073,16147,341),(16162,16909,233)],.bands [(12343,12709,114),(12721,14999,707),(15011,15842,261),(15854,16424,179),(16438,16517,30),(16531,16909,119)],.bands [(12343,12491,48),(12503,12557,19),(12568,14537,609),(14548,16909,736)],.bands [(12344,12647,97),(12658,14138,461),(14149,16649,777),(16661,16909,80)],.bands [(12343,13271,289),(13282,14722,443),(14734,15503,245),(15514,16909,437)],.bands [(12343,15349,931),(15361,15812,141),(15823,16909,339)],.bands [(12343,13204,272),(13217,13669,142),(13681,16909,1000)],.bands [(12343,14074,540),(14087,16909,876)],.bands [(12343,12497,50),(12508,12653,49),(12664,13616,300),(13627,14327,213),(14338,16217,588),(16229,16306,27),(16318,16778,147),(16789,16909,40)],.bands [(12343,16153,1185),(16166,16909,232)],.bands [(12343,12527,58),(12538,13802,393),(13813,15107,401),(15118,15413,96),(15424,15692,85),(15703,16034,109),(16046,16403,114),(16414,16871,143),(16882,16909,13)],.bands [(12343,12377,13),(12388,12842,146),(12853,14141,398),(14152,15754,499),(15766,15844,28),(15856,16592,232),(16603,16909,98)],.bands [(12343,15506,979),(15517,16349,265),(16361,16652,92),(16663,16906,77)],.bands [(12343,14206,580),(14218,16532,716),(16543,16909,117)],.bands [(12343,13868,475),(13879,16007,663),(16019,16909,278)],.bands [(12343,12938,187),(12949,13187,80),(13198,13682,150),(13693,16909,999)],.bands [(12343,12692,111),(12704,15482,861),(15493,16781,401),(16792,16909,39)],.bands [(12343,13591,393),(13603,14177,174),(14188,15019,258),(15031,16909,585)],.bands [(12343,13129,249),(13141,14957,562),(14968,15452,152),(15464,15544,27),(15556,16847,404),(16858,16909,19)],.bands [(12343,15109,856),(15121,16322,379),(16333,16909,181)],.bands [(12343,12479,46),(12491,13037,172),(13049,16909,1195)],.bands [(12343,13753,441),(13766,14431,205),(14444,16909,771)],.bands [(12343,12542,64),(12553,16351,1184),(16363,16909,169)],.bands [(12343,13444,347),(13456,15734,705),(15748,16421,212),(16433,16909,151)],.bands [(12343,13411,334),(13423,14687,389),(14698,14804,35),(14816,14996,60),(15007,15272,85),(15284,16637,425),(16648,16909,83)],.bands [(12343,13382,326),(13393,15023,501),(15034,15332,97),(15343,16169,257),(16183,16909,230)],.bands [(12343,12886,171),(12898,14719,564),(14731,15182,147),(15193,16574,433),(16586,16699,37),(16711,16909,64)],.bands [(12343,12484,47),(12497,12854,114),(12868,13201,107),(13214,13666,143),(13679,16909,1004)],.bands [(12343,15586,1003),(15601,16909,409)]]) (.bands [(16921,17687,249)])
theorem bounded1648 : Bounded primes 10 4423 domain1648 :=
  sound (cert := cert1648) (fuel := 3) (by decide +kernel)
#print axioms bounded1648

private def cert1649 : Certificate := .bands [(12343,13129,259),(13141,15062,612),(15073,17687,837)]
theorem bounded1649 : Bounded primes 10 4423 domain1649 :=
  sound (cert := cert1649) (fuel := 1) (by decide +kernel)
#print axioms bounded1649

private def cert1650 : Certificate := .bands [(12343,13172,273),(13183,16306,999),(16318,17687,440)]
theorem bounded1650 : Bounded primes 10 4423 domain1650 :=
  sound (cert := cert1650) (fuel := 1) (by decide +kernel)
#print axioms bounded1650

private def cert1651 : Certificate := .bands [(12343,15842,1123),(15854,17687,588)]
theorem bounded1651 : Bounded primes 10 4423 domain1651 :=
  sound (cert := cert1651) (fuel := 1) (by decide +kernel)
#print axioms bounded1651

private def cert1652 : Certificate := .bands [(12343,15452,996),(15464,16351,285),(16363,17687,428)]
theorem bounded1652 : Bounded primes 10 4423 domain1652 :=
  sound (cert := cert1652) (fuel := 1) (by decide +kernel)
#print axioms bounded1652

private def cert1653 : Certificate := .bands [(12343,16699,1393),(16711,17177,151),(17188,17687,163)]
theorem bounded1653 : Bounded primes 10 4423 domain1653 :=
  sound (cert := cert1653) (fuel := 1) (by decide +kernel)
#print axioms bounded1653

private def cert1654 : Certificate := .bands [(12343,12527,62),(12538,14207,537),(14218,15754,494),(15766,17687,618)]
theorem bounded1654 : Bounded primes 10 4423 domain1654 :=
  sound (cert := cert1654) (fuel := 1) (by decide +kernel)
#print axioms bounded1654

private def cert1655 : Certificate := .bands [(12343,15023,861),(15034,16487,468),(16498,17687,384)]
theorem bounded1655 : Bounded primes 10 4423 domain1655 :=
  sound (cert := cert1655) (fuel := 1) (by decide +kernel)
#print axioms bounded1655

private def cert1656 : Certificate := .bands [(12343,14723,762),(14734,15109,126),(15121,15413,97),(15424,17687,725)]
theorem bounded1656 : Bounded primes 10 4423 domain1656 :=
  sound (cert := cert1656) (fuel := 1) (by decide +kernel)
#print axioms bounded1656

private def cert1657 : Certificate := .bands [(12343,14687,750),(14698,15503,263),(15514,15586,27),(15601,16532,301),(16543,17522,316),(17533,17687,53)]
theorem bounded1657 : Bounded primes 10 4423 domain1657 :=
  sound (cert := cert1657) (fuel := 1) (by decide +kernel)
#print axioms bounded1657

private def cert1658 : Certificate := .bands [(12343,12491,52),(12503,13868,437),(13879,16574,865),(16586,17687,353)]
theorem bounded1658 : Bounded primes 10 4423 domain1658 :=
  sound (cert := cert1658) (fuel := 1) (by decide +kernel)
#print axioms bounded1658

private def cert1659 : Certificate := .bands [(12343,12709,122),(12721,15544,903),(15556,16147,193),(16162,16403,80),(16414,17687,410)]
theorem bounded1659 : Bounded primes 10 4423 domain1659 :=
  sound (cert := cert1659) (fuel := 1) (by decide +kernel)
#print axioms bounded1659

private def cert1660 : Certificate := .bands [(12343,13697,438),(13708,17687,1274)]
theorem bounded1660 : Bounded primes 10 4423 domain1660 :=
  sound (cert := cert1660) (fuel := 1) (by decide +kernel)
#print axioms bounded1660

private def cert1661 : Certificate := .bands [(12343,13271,300),(13282,15844,824),(15856,16322,151),(16333,17687,437)]
theorem bounded1661 : Bounded primes 10 4423 domain1661 :=
  sound (cert := cert1661) (fuel := 1) (by decide +kernel)
#print axioms bounded1661

private def cert1662 : Certificate := .bands [(12343,13616,413),(13627,17687,1298)]
theorem bounded1662 : Bounded primes 10 4423 domain1662 :=
  sound (cert := cert1662) (fuel := 1) (by decide +kernel)
#print axioms bounded1662

private def cert1663 : Certificate := .bands [(12343,13444,356),(13456,17687,1351)]
theorem bounded1663 : Bounded primes 10 4423 domain1663 :=
  sound (cert := cert1663) (fuel := 1) (by decide +kernel)
#print axioms bounded1663

private def cert1664 : Certificate := .bands [(12343,12497,53),(12508,12842,113),(12853,14431,504),(14444,15332,291),(15343,17687,748)]
theorem bounded1664 : Bounded primes 10 4423 domain1664 :=
  sound (cert := cert1664) (fuel := 1) (by decide +kernel)
#print axioms bounded1664

private def cert1665 : Certificate := .bands [(12343,13187,277),(13198,15506,739),(15517,17687,695)]
theorem bounded1665 : Bounded primes 10 4423 domain1665 :=
  sound (cert := cert1665) (fuel := 1) (by decide +kernel)
#print axioms bounded1665

private def cert1666 : Certificate := .bands [(12343,12542,68),(12553,14996,786),(15007,17687,857)]
theorem bounded1666 : Bounded primes 10 4423 domain1666 :=
  sound (cert := cert1666) (fuel := 1) (by decide +kernel)
#print axioms bounded1666

private def cert1667 : Certificate := .bands [(12343,12886,178),(12898,15812,936),(15823,17492,536),(17503,17687,63)]
theorem bounded1667 : Bounded primes 10 4423 domain1667 :=
  sound (cert := cert1667) (fuel := 1) (by decide +kernel)
#print axioms bounded1667

private def cert1668 : Certificate := .bands [(12343,14138,575),(14149,16153,642),(16166,17687,490)]
theorem bounded1668 : Bounded primes 10 4423 domain1668 :=
  sound (cert := cert1668) (fuel := 1) (by decide +kernel)
#print axioms bounded1668

private def cert1669 : Certificate := .bands [(12343,13666,428),(13679,17687,1282)]
theorem bounded1669 : Bounded primes 10 4423 domain1669 :=
  sound (cert := cert1669) (fuel := 1) (by decide +kernel)
#print axioms bounded1669

private def cert1670 : Certificate := .bands [(12343,13753,455),(13766,14177,134),(14188,16976,895),(16988,17687,228)]
theorem bounded1670 : Bounded primes 10 4423 domain1670 :=
  sound (cert := cert1670) (fuel := 1) (by decide +kernel)
#print axioms bounded1670

end Fleet687.Component.Case10
