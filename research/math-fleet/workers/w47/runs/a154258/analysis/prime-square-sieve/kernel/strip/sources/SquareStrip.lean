import SquareStripRoots000
import SquareStripRoots001
import SquareStripRoots002
import SquareStripRoots003
import SquareStripRoots004
import SquareStripRoots005
import SquareStripRoots006
import SquareStripRoots007
import SquareStripRoots008
import SquareStripRoots009
import SquareStripRoots010
import SquareStripRoots011
import SquareStripRoots012
import SquareStripRoots013
import SquareStripRoots014
import SquareStripRoots015
import SquareStripRoots016
import SquareStripRoots017
import SquareStripRoots018
import SquareStripRoots019
import SquareStripRoots020
import SquareStripRoots021
import SquareStripRoots022
import SquareStripRoots023
import SquareStripRoots024
import SquareStripRoots025
import SquareStripRoots026
import SquareStripRoots027
import SquareStripRoots028
import SquareStripRoots029
import SquareStripRoots030
import SquareStripRoots031
import SquareStripRoots032
import SquareStripRoots033
import SquareStripRoots034
import SquareStripRoots035
import SquareStripRoots036
import SquareStripRoots037
import SquareStripRoots038
import SquareStripRoots039
import SquareStripRoots040
import SquareStripRoots041
import SquareStripRoots042
import SquareStripRoots043
import SquareStripRoots044
import SquareStripRoots045
import SquareStripRoots046
import SquareStripRoots047
import SquareStripRoots048
import SquareStripRoots049
import SquareStripRoots050
import SquareStripRoots051
import SquareStripRoots052
import SquareStripRoots053
import SquareStripRoots054
import SquareStripRoots055
import SquareStripRoots056
import SquareStripRoots057
import SquareStripRoots058
import SquareStripRoots059
import SquareStripRoots060
import SquareStripRoots061
import SquareStripRoots062
import SquareStripRoots063
import SquareStripRoots064
import SquareStripRoots065

namespace SunA154258.SquareCertificate
namespace LucasData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem all_represented (m : ℕ) (low : 1732051 ≤ m) (high : m < 2000001)
    (prime : m.Prime) : Represented m := by
  by_cases h1867219 : m < 1867219
  ·
    by_cases h1797587 : m < 1797587
    ·
      by_cases h1764819 : m < 1764819
      ·
        by_cases h1748435 : m < 1748435
        ·
          by_cases h1740243 : m < 1740243
          ·
            by_cases h1736147 : m < 1736147
            ·
              exact group1732051 m low h1736147 prime
            ·
              exact group1736147 m (Nat.le_of_not_gt h1736147) h1740243 prime
          ·
            by_cases h1744339 : m < 1744339
            ·
              exact group1740243 m (Nat.le_of_not_gt h1740243) h1744339 prime
            ·
              exact group1744339 m (Nat.le_of_not_gt h1744339) h1748435 prime
        ·
          by_cases h1756627 : m < 1756627
          ·
            by_cases h1752531 : m < 1752531
            ·
              exact group1748435 m (Nat.le_of_not_gt h1748435) h1752531 prime
            ·
              exact group1752531 m (Nat.le_of_not_gt h1752531) h1756627 prime
          ·
            by_cases h1760723 : m < 1760723
            ·
              exact group1756627 m (Nat.le_of_not_gt h1756627) h1760723 prime
            ·
              exact group1760723 m (Nat.le_of_not_gt h1760723) h1764819 prime
      ·
        by_cases h1781203 : m < 1781203
        ·
          by_cases h1773011 : m < 1773011
          ·
            by_cases h1768915 : m < 1768915
            ·
              exact group1764819 m (Nat.le_of_not_gt h1764819) h1768915 prime
            ·
              exact group1768915 m (Nat.le_of_not_gt h1768915) h1773011 prime
          ·
            by_cases h1777107 : m < 1777107
            ·
              exact group1773011 m (Nat.le_of_not_gt h1773011) h1777107 prime
            ·
              exact group1777107 m (Nat.le_of_not_gt h1777107) h1781203 prime
        ·
          by_cases h1789395 : m < 1789395
          ·
            by_cases h1785299 : m < 1785299
            ·
              exact group1781203 m (Nat.le_of_not_gt h1781203) h1785299 prime
            ·
              exact group1785299 m (Nat.le_of_not_gt h1785299) h1789395 prime
          ·
            by_cases h1793491 : m < 1793491
            ·
              exact group1789395 m (Nat.le_of_not_gt h1789395) h1793491 prime
            ·
              exact group1793491 m (Nat.le_of_not_gt h1793491) h1797587 prime
    ·
      by_cases h1830355 : m < 1830355
      ·
        by_cases h1813971 : m < 1813971
        ·
          by_cases h1805779 : m < 1805779
          ·
            by_cases h1801683 : m < 1801683
            ·
              exact group1797587 m (Nat.le_of_not_gt h1797587) h1801683 prime
            ·
              exact group1801683 m (Nat.le_of_not_gt h1801683) h1805779 prime
          ·
            by_cases h1809875 : m < 1809875
            ·
              exact group1805779 m (Nat.le_of_not_gt h1805779) h1809875 prime
            ·
              exact group1809875 m (Nat.le_of_not_gt h1809875) h1813971 prime
        ·
          by_cases h1822163 : m < 1822163
          ·
            by_cases h1818067 : m < 1818067
            ·
              exact group1813971 m (Nat.le_of_not_gt h1813971) h1818067 prime
            ·
              exact group1818067 m (Nat.le_of_not_gt h1818067) h1822163 prime
          ·
            by_cases h1826259 : m < 1826259
            ·
              exact group1822163 m (Nat.le_of_not_gt h1822163) h1826259 prime
            ·
              exact group1826259 m (Nat.le_of_not_gt h1826259) h1830355 prime
      ·
        by_cases h1846739 : m < 1846739
        ·
          by_cases h1838547 : m < 1838547
          ·
            by_cases h1834451 : m < 1834451
            ·
              exact group1830355 m (Nat.le_of_not_gt h1830355) h1834451 prime
            ·
              exact group1834451 m (Nat.le_of_not_gt h1834451) h1838547 prime
          ·
            by_cases h1842643 : m < 1842643
            ·
              exact group1838547 m (Nat.le_of_not_gt h1838547) h1842643 prime
            ·
              exact group1842643 m (Nat.le_of_not_gt h1842643) h1846739 prime
        ·
          by_cases h1854931 : m < 1854931
          ·
            by_cases h1850835 : m < 1850835
            ·
              exact group1846739 m (Nat.le_of_not_gt h1846739) h1850835 prime
            ·
              exact group1850835 m (Nat.le_of_not_gt h1850835) h1854931 prime
          ·
            by_cases h1859027 : m < 1859027
            ·
              exact group1854931 m (Nat.le_of_not_gt h1854931) h1859027 prime
            ·
              by_cases h1863123 : m < 1863123
              ·
                exact group1859027 m (Nat.le_of_not_gt h1859027) h1863123 prime
              ·
                exact group1863123 m (Nat.le_of_not_gt h1863123) h1867219 prime
  ·
    by_cases h1932755 : m < 1932755
    ·
      by_cases h1899987 : m < 1899987
      ·
        by_cases h1883603 : m < 1883603
        ·
          by_cases h1875411 : m < 1875411
          ·
            by_cases h1871315 : m < 1871315
            ·
              exact group1867219 m (Nat.le_of_not_gt h1867219) h1871315 prime
            ·
              exact group1871315 m (Nat.le_of_not_gt h1871315) h1875411 prime
          ·
            by_cases h1879507 : m < 1879507
            ·
              exact group1875411 m (Nat.le_of_not_gt h1875411) h1879507 prime
            ·
              exact group1879507 m (Nat.le_of_not_gt h1879507) h1883603 prime
        ·
          by_cases h1891795 : m < 1891795
          ·
            by_cases h1887699 : m < 1887699
            ·
              exact group1883603 m (Nat.le_of_not_gt h1883603) h1887699 prime
            ·
              exact group1887699 m (Nat.le_of_not_gt h1887699) h1891795 prime
          ·
            by_cases h1895891 : m < 1895891
            ·
              exact group1891795 m (Nat.le_of_not_gt h1891795) h1895891 prime
            ·
              exact group1895891 m (Nat.le_of_not_gt h1895891) h1899987 prime
      ·
        by_cases h1916371 : m < 1916371
        ·
          by_cases h1908179 : m < 1908179
          ·
            by_cases h1904083 : m < 1904083
            ·
              exact group1899987 m (Nat.le_of_not_gt h1899987) h1904083 prime
            ·
              exact group1904083 m (Nat.le_of_not_gt h1904083) h1908179 prime
          ·
            by_cases h1912275 : m < 1912275
            ·
              exact group1908179 m (Nat.le_of_not_gt h1908179) h1912275 prime
            ·
              exact group1912275 m (Nat.le_of_not_gt h1912275) h1916371 prime
        ·
          by_cases h1924563 : m < 1924563
          ·
            by_cases h1920467 : m < 1920467
            ·
              exact group1916371 m (Nat.le_of_not_gt h1916371) h1920467 prime
            ·
              exact group1920467 m (Nat.le_of_not_gt h1920467) h1924563 prime
          ·
            by_cases h1928659 : m < 1928659
            ·
              exact group1924563 m (Nat.le_of_not_gt h1924563) h1928659 prime
            ·
              exact group1928659 m (Nat.le_of_not_gt h1928659) h1932755 prime
    ·
      by_cases h1965523 : m < 1965523
      ·
        by_cases h1949139 : m < 1949139
        ·
          by_cases h1940947 : m < 1940947
          ·
            by_cases h1936851 : m < 1936851
            ·
              exact group1932755 m (Nat.le_of_not_gt h1932755) h1936851 prime
            ·
              exact group1936851 m (Nat.le_of_not_gt h1936851) h1940947 prime
          ·
            by_cases h1945043 : m < 1945043
            ·
              exact group1940947 m (Nat.le_of_not_gt h1940947) h1945043 prime
            ·
              exact group1945043 m (Nat.le_of_not_gt h1945043) h1949139 prime
        ·
          by_cases h1957331 : m < 1957331
          ·
            by_cases h1953235 : m < 1953235
            ·
              exact group1949139 m (Nat.le_of_not_gt h1949139) h1953235 prime
            ·
              exact group1953235 m (Nat.le_of_not_gt h1953235) h1957331 prime
          ·
            by_cases h1961427 : m < 1961427
            ·
              exact group1957331 m (Nat.le_of_not_gt h1957331) h1961427 prime
            ·
              exact group1961427 m (Nat.le_of_not_gt h1961427) h1965523 prime
      ·
        by_cases h1981907 : m < 1981907
        ·
          by_cases h1973715 : m < 1973715
          ·
            by_cases h1969619 : m < 1969619
            ·
              exact group1965523 m (Nat.le_of_not_gt h1965523) h1969619 prime
            ·
              exact group1969619 m (Nat.le_of_not_gt h1969619) h1973715 prime
          ·
            by_cases h1977811 : m < 1977811
            ·
              exact group1973715 m (Nat.le_of_not_gt h1973715) h1977811 prime
            ·
              exact group1977811 m (Nat.le_of_not_gt h1977811) h1981907 prime
        ·
          by_cases h1990099 : m < 1990099
          ·
            by_cases h1986003 : m < 1986003
            ·
              exact group1981907 m (Nat.le_of_not_gt h1981907) h1986003 prime
            ·
              exact group1986003 m (Nat.le_of_not_gt h1986003) h1990099 prime
          ·
            by_cases h1994195 : m < 1994195
            ·
              exact group1990099 m (Nat.le_of_not_gt h1990099) h1994195 prime
            ·
              by_cases h1998291 : m < 1998291
              ·
                exact group1994195 m (Nat.le_of_not_gt h1994195) h1998291 prime
              ·
                exact group1998291 m (Nat.le_of_not_gt h1998291) high prime

#print axioms all_represented

end LucasData
end SunA154258.SquareCertificate
