import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0001920 (j : Fin 96) (h : (1920+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(1920+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 1920 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 11527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1924 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 3851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1926 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 34687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1930 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 3863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1932 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 23197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1936 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 15497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1938 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 7757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1942 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 46633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1944 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 31121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1948 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 35083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1950 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 70237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1954 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 3911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1956 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 7829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1960 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 3923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1962 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 7853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1966 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 15737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1968 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 7877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1972 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 3947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1974 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 7901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1978 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 47497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1980 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 11887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1984 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 15881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1986 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 7949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1990 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 23893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1992 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 11959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 1996 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 95857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 1998 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 35983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2002 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 4007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2004 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 24061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2008 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 4019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2010 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 24133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 2012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 2014 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 24181)⟩
end Erdos203Work.SmallBound
