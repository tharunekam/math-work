import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0001824 (j : Fin 96) (h : (1824+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(1824+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 1824 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 29201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1828 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 3659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1830 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 10987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1834 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 3671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1836 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 7349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1840 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 11047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1842 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 11059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1846 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 11083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1848 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 22189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1852 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 11119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1854 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 11131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1858 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 3719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1860 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 89329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1864 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 22381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1866 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 29873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1870 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 14969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1872 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 11239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1876 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 15017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1878 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 7517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1882 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 3767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1884 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 7541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1888 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 3779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1890 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 34039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1894 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 15161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1896 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 7589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1900 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 3803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1902 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 30449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1906 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 11443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1908 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 45817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1912 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 137737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1914 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 11491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1918 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 23029)⟩
end Erdos203Work.SmallBound
