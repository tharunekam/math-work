import Case10Data

namespace Fleet687.Component.Case10
open Fleet687.Component
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def cert1779 : Certificate := .bands [(12238,12443,72),(12457,14174,564),(14186,14837,219),(14848,14909,23),(14921,15482,188),(15493,17687,725)]
theorem bounded1779 : Bounded primes 10 4423 domain1779 :=
  sound (cert := cert1779) (fuel := 1) (by decide +kernel)
#print axioms bounded1779

private def cert1780 : Certificate := .bands [(12238,12514,95),(12526,14264,572),(14276,15416,378),(15427,15962,176),(15973,16337,122),(16348,16678,108),(16691,17687,340)]
theorem bounded1780 : Bounded primes 10 4423 domain1780 :=
  sound (cert := cert1780) (fuel := 1) (by decide +kernel)
#print axioms bounded1780

private def cert1781 : Certificate := .bands [(12238,12332,34),(12343,12814,159),(12827,13532,232),(13543,17687,1363)]
theorem bounded1781 : Bounded primes 10 4423 domain1781 :=
  sound (cert := cert1781) (fuel := 1) (by decide +kernel)
#print axioms bounded1781

private def cert1782 : Certificate := .bands [(12238,12289,18),(12301,14636,771),(14647,14998,120),(15011,15878,284),(15889,16426,178),(16439,16909,158),(16921,17687,261)]
theorem bounded1782 : Bounded primes 10 4423 domain1782 :=
  sound (cert := cert1782) (fuel := 1) (by decide +kernel)
#print axioms bounded1782

private def cert1783 : Certificate := .bands [(12238,13276,347),(13289,14891,529),(14902,14957,20),(14968,15023,19),(15034,15692,224),(15703,16034,107),(16046,17207,384),(17218,17687,163)]
theorem bounded1783 : Bounded primes 10 4423 domain1783 :=
  sound (cert := cert1783) (fuel := 1) (by decide +kernel)
#print axioms bounded1783

private def cert1784 : Certificate := .bands [(12238,12956,241),(12967,16637,1204),(16649,16981,114),(16993,17687,237)]
theorem bounded1784 : Bounded primes 10 4423 domain1784 :=
  sound (cert := cert1784) (fuel := 1) (by decide +kernel)
#print axioms bounded1784

private def cert1785 : Certificate := .bands [(12238,13487,409),(13498,17327,1259),(17338,17687,122)]
theorem bounded1785 : Bounded primes 10 4423 domain1785 :=
  sound (cert := cert1785) (fuel := 1) (by decide +kernel)
#print axioms bounded1785

private def cert1786 : Certificate := .cut 12269 (.bands [(12238,12269,12)]) (.residue 31 [.bands [(12281,12332,20),(12344,16673,1377),(16684,17687,325)],.bands [(12281,13109,268),(13121,13697,184),(13708,14909,386),(14921,17687,880)],.bands [(12281,12521,79),(12533,13172,207),(13183,13634,145),(13646,15062,449),(15073,16337,407),(16348,17203,272),(17216,17687,158)],.bands [(12281,14753,792),(14764,14998,78),(15014,15031,5),(15044,15842,258),(15853,15929,28),(15941,16426,153),(16439,17233,256),(17246,17687,150)],.bands [(12281,12647,123),(12658,12956,96),(12967,14537,502),(14548,15902,430),(15913,17327,449),(17338,17687,118)],.bands [(12283,15313,963),(15326,15623,98),(15634,17078,460),(17089,17687,197)],.bands [(12281,15962,1170),(15973,16678,225),(16691,16892,71),(16904,17687,255)],.bands [(12281,13207,300),(13219,13487,84),(13498,14141,207),(14152,14636,158),(14647,17687,970)],.bands [(12281,16622,1376),(16633,17687,343)],.bands [(12281,13427,367),(13438,14174,239),(14186,14264,28),(14276,15878,510),(15889,16217,106),(16228,16592,119),(16603,17177,186),(17188,17642,151),(17653,17687,15)],.bands [(12281,14327,654),(14338,14606,88),(14617,14912,98),(14923,17687,877)],.bands [(12281,13864,506),(13876,17207,1056),(17218,17582,120),(17593,17687,35)],.bands [(12281,15416,998),(15427,15692,86),(15703,17687,633)],.bands [(12281,13213,301),(13226,14891,535),(14902,17687,885)],.bands [(12281,13306,332),(13318,15167,588),(15178,17687,799)],.bands [(12281,13276,319),(13289,14669,441),(14681,17558,917),(17569,17687,42)],.bands [(12281,13031,247),(13042,13714,213),(13726,16034,729),(16048,17687,527)],.bands [(12281,12289,5),(12301,12751,150),(12763,12842,29),(12853,15881,962),(15892,17686,576)],.bands [(12281,12692,136),(12703,12814,38),(12827,13532,225),(13543,15482,620),(15493,16594,348),(16606,17687,348)],.bands [(12281,13592,419),(13603,13868,89),(13879,14059,60),(14071,14176,35),(14188,15019,266),(15031,17309,725),(17321,17687,123)],.bands [(12281,12443,58),(12457,14957,797),(14968,15419,149),(15434,16384,298),(16396,16847,147),(16858,17687,270)],.bands [(12281,13997,549),(14008,16321,736),(16333,16909,184),(16921,17099,60),(17111,17441,110),(17452,17687,80)],.bands [(12281,14431,688),(14444,14893,146),(14906,15581,218),(15592,15859,84),(15871,17687,585)],.bands [(12281,15143,911),(15154,17561,765),(17572,17687,41)],.bands [(12281,13718,461),(13729,17687,1261)],.bands [(12281,14837,814),(14848,14996,51),(15007,17132,675),(17144,17687,179)],.bands [(12281,15926,1157),(15937,16637,223),(16649,17687,337)],.bands [(12281,13382,353),(13393,15023,520),(15038,17687,847)],.bands [(12281,12514,80),(12526,15959,1086),(15971,16889,296),(16901,17687,256)],.bands [(12281,14687,764),(14698,17477,885),(17488,17687,69)],.bands [(12281,14657,754),(14668,16981,735),(16993,17102,39),(17113,17687,189)]])
theorem bounded1786 : Bounded primes 10 4423 domain1786 :=
  sound (cert := cert1786) (fuel := 3) (by decide +kernel)
#print axioms bounded1786

private def cert1787 : Certificate := .bands [(12238,14431,721),(14444,15859,466),(15871,17687,604)]
theorem bounded1787 : Bounded primes 10 4423 domain1787 :=
  sound (cert := cert1787) (fuel := 1) (by decide +kernel)
#print axioms bounded1787

private def cert1788 : Certificate := .bands [(12238,12842,201),(12853,14912,678),(14923,15419,166),(15434,16847,465),(16858,17687,281)]
theorem bounded1788 : Bounded primes 10 4423 domain1788 :=
  sound (cert := cert1788) (fuel := 1) (by decide +kernel)
#print axioms bounded1788

private def cert1789 : Certificate := .bands [(12238,13697,481),(13708,14176,155),(14188,16622,800),(16633,17687,355)]
theorem bounded1789 : Bounded primes 10 4423 domain1789 :=
  sound (cert := cert1789) (fuel := 1) (by decide +kernel)
#print axioms bounded1789

private def cert1790 : Certificate := .bands [(12238,15881,1197),(15892,17687,593)]
theorem bounded1790 : Bounded primes 10 4423 domain1790 :=
  sound (cert := cert1790) (fuel := 1) (by decide +kernel)
#print axioms bounded1790

private def cert1791 : Certificate := .bands [(12238,15842,1183),(15853,16322,158),(16333,17687,448)]
theorem bounded1791 : Bounded primes 10 4423 domain1791 :=
  sound (cert := cert1791) (fuel := 1) (by decide +kernel)
#print axioms bounded1791

private def cert1792 : Certificate := .bands [(12238,13172,310),(13183,14141,318),(14152,14893,247),(14906,17309,788),(17321,17687,128)]
theorem bounded1792 : Bounded primes 10 4423 domain1792 :=
  sound (cert := cert1792) (fuel := 1) (by decide +kernel)
#print axioms bounded1792

private def cert1793 : Certificate := .bands [(12238,13864,535),(13876,17687,1254)]
theorem bounded1793 : Bounded primes 10 4423 domain1793 :=
  sound (cert := cert1793) (fuel := 1) (by decide +kernel)
#print axioms bounded1793

private def cert1794 : Certificate := .bands [(17698,17792,34)]
theorem bounded1794 : Bounded primes 10 4423 domain1794 :=
  sound (cert := cert1794) (fuel := 1) (by decide +kernel)
#print axioms bounded1794

private def cert1795 : Certificate := .bands [(12238,12956,251),(12967,13109,54),(13121,13697,197),(13708,15692,683),(15703,17792,722)]
theorem bounded1795 : Bounded primes 10 4423 domain1795 :=
  sound (cert := cert1795) (fuel := 1) (by decide +kernel)
#print axioms bounded1795

private def cert1796 : Certificate := .cut 12692 (.bands [(12238,12692,158)]) (.cut 17327 (.residue 23 [.bands [(12703,15332,865),(15343,15959,204),(15971,17327,446)],.bands [(12703,14117,467),(14128,17327,1050)],.bands [(12703,13382,225),(13393,14992,528),(15007,17132,698),(17144,17327,63)],.bands [(12703,13634,305),(13646,14327,225),(14338,15062,242),(15073,16673,527),(16684,17203,172),(17216,17327,42)],.bands [(12703,13109,136),(13121,13592,158),(13603,15019,466),(15031,16187,384),(16199,17327,374)],.bands [(12703,16697,1308),(16708,17327,209)],.bands [(12703,13847,377),(13859,17327,1139)],.bands [(12706,14537,601),(14548,16217,550),(16228,17327,364)],.bands [(12703,15317,862),(15328,15482,53),(15493,16931,469),(16942,17326,131)],.bands [(12703,15416,893),(15427,15962,177),(15973,16171,68),(16183,16678,163),(16691,17327,216)],.bands [(12703,12814,39),(12827,13532,234),(13543,17327,1243)],.bands [(12703,14636,635),(14647,14998,121),(15011,16426,465),(16438,16909,158),(16921,17327,136)],.bands [(12703,13276,192),(13289,14957,553),(14968,15692,240),(15703,17207,491),(17218,17327,40)],.bands [(12703,12956,85),(12967,13051,30),(13063,16637,1174),(16651,16981,111),(16993,17327,115)],.bands [(12703,15902,1052),(15913,17327,467)],.bands [(12703,14687,648),(14698,17327,866)],.bands [(12703,14431,567),(14444,17327,950)],.bands [(12703,15419,894),(15434,15881,149),(15892,16847,316),(16859,17327,157)],.bands [(12703,13697,329),(13708,14177,157),(14188,15656,488),(15667,16112,153),(16123,17327,391)],.bands [(12703,14986,755),(14998,15032,10),(15044,17327,754)],.bands [(12703,13907,391),(13918,15842,640),(15853,16322,158),(16333,17327,327)],.bands [(12703,13171,156),(13183,14138,316),(14152,17327,1044)],.bands [(12703,15313,860),(15326,17327,656)]]) (.bands [(17338,17792,160)]))
theorem bounded1796 : Bounded primes 10 4423 domain1796 :=
  sound (cert := cert1796) (fuel := 4) (by decide +kernel)
#print axioms bounded1796

private def cert1797 : Certificate := .bands [(12238,13532,444),(13543,14327,274),(14338,16322,683),(16333,16909,196),(16921,17792,306)]
theorem bounded1797 : Bounded primes 10 4423 domain1797 :=
  sound (cert := cert1797) (fuel := 1) (by decide +kernel)
#print axioms bounded1797

private def cert1798 : Certificate := .bands [(12238,12332,35),(12343,14141,620),(14152,14996,293),(15007,17792,958)]
theorem bounded1798 : Bounded primes 10 4423 domain1798 :=
  sound (cert := cert1798) (fuel := 1) (by decide +kernel)
#print axioms bounded1798

private def cert1799 : Certificate := .bands [(12238,14537,786),(14548,17791,1116)]
theorem bounded1799 : Bounded primes 10 4423 domain1799 :=
  sound (cert := cert1799) (fuel := 1) (by decide +kernel)
#print axioms bounded1799

private def cert1800 : Certificate := .bands [(12238,14636,823),(14647,14957,114),(14968,17792,966)]
theorem bounded1800 : Bounded primes 10 4423 domain1800 :=
  sound (cert := cert1800) (fuel := 1) (by decide +kernel)
#print axioms bounded1800

private def cert1801 : Certificate := .bands [(12238,13172,324),(13183,15416,769),(15427,17749,799),(17761,17792,15)]
theorem bounded1801 : Bounded primes 10 4423 domain1801 :=
  sound (cert := cert1801) (fuel := 1) (by decide +kernel)
#print axioms bounded1801

private def cert1802 : Certificate := .bands [(12238,15962,1274),(15973,17792,630)]
theorem bounded1802 : Bounded primes 10 4423 domain1802 :=
  sound (cert := cert1802) (fuel := 1) (by decide +kernel)
#print axioms bounded1802

private def cert1803 : Certificate := .bands [(12238,13382,392),(13393,13592,74),(13603,14177,200),(14188,17203,1034),(17216,17792,204)]
theorem bounded1803 : Bounded primes 10 4423 domain1803 :=
  sound (cert := cert1803) (fuel := 1) (by decide +kernel)
#print axioms bounded1803

private def cert1804 : Certificate := .bands [(12238,15019,954),(15031,17792,951)]
theorem bounded1804 : Bounded primes 10 4423 domain1804 :=
  sound (cert := cert1804) (fuel := 1) (by decide +kernel)
#print axioms bounded1804

end Fleet687.Component.Case10
