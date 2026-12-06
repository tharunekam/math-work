import Init

/-! Signed binary covers for five historical Green17 H4 subtrees. -/

namespace W117SharedFrontiers

abbrev Lit := Nat × Bool
def Holds (f : Nat → Bool) (stem : List Lit) : Prop :=
  ∀ z ∈ stem, f z.1 = z.2

inductive Tree where
  | leaf (index : Nat)
  | branch (x : Nat) (yes no : Tree)

def rows : Tree → List Lit → List (Nat × List Lit)
  | .leaf i, stem => [(i, stem)]
  | .branch x yes no, stem =>
    rows yes (stem ++ [(x, true)]) ++ rows no (stem ++ [(x, false)])

private theorem push_hold {f : Nat → Bool} {stem : List Lit} (hs : Holds f stem)
    {x : Nat} {b : Bool} (hx : f x = b) : Holds f (stem ++ [(x,b)]) := by
  intro z hz
  rcases List.mem_append.mp hz with before | last
  · exact hs z before
  · rcases List.mem_singleton.mp last with rfl
    exact hx

theorem covered (tree : Tree) (f : Nat → Bool) (stem : List Lit) (hs : Holds f stem) :
    ∃ row ∈ rows tree stem, Holds f row.2 := by
  induction tree generalizing stem with
  | leaf i => exact ⟨(i,stem), by simp [rows], hs⟩
  | branch x yes no iy ino =>
    cases hx : f x with
    | false =>
      obtain ⟨r,hr,hh⟩ := ino _ (push_hold hs hx)
      exact ⟨r,List.mem_append_right _ hr,hh⟩
    | true =>
      obtain ⟨r,hr,hh⟩ := iy _ (push_hold hs hx)
      exact ⟨r,List.mem_append_left _ hr,hh⟩

theorem blocked (tree : Tree) (f : Nat → Bool) (stem : List Lit)
    (allbad : ∀ row ∈ rows tree stem, ¬Holds f row.2) : ¬Holds f stem := by
  intro h
  obtain ⟨r,hr,hh⟩ := covered tree f stem h
  exact allbad r hr hh

namespace Cut1874

def decision : Tree := (.branch 216 (.leaf 1874) (.branch 232 (.leaf 1875) (.branch 228 (.leaf 1876) (.branch 248 (.leaf 1877) (.branch 252 (.leaf 1878) (.branch 256 (.branch 218 (.branch 188 (.branch 235 (.branch 197 (.branch 230 (.leaf 1879) (.branch 254 (.leaf 1880) (.branch 242 (.leaf 1881) (.branch 227 (.leaf 1882) (.branch 260 (.leaf 1883) (.branch 245 (.branch 122 (.leaf 1884) (.branch 140 (.leaf 1885) (.branch 194 (.branch 183 (.leaf 1886) (.branch 199 (.branch 150 (.leaf 1887) (.branch 160 (.leaf 1888) (.branch 250 (.branch 165 (.leaf 1889) (.branch 155 (.branch 171 (.branch 146 (.leaf 1890) (.branch 147 (.branch 137 (.branch 156 (.leaf 1891) (.branch 226 (.leaf 1892) (.leaf 1893))) (.branch 193 (.leaf 1894) (.leaf 1895))) (.leaf 1896))) (.branch 147 (.leaf 1897) (.leaf 1898))) (.leaf 1899))) (.leaf 1900)))) (.branch 207 (.leaf 1901) (.leaf 1902)))) (.branch 185 (.leaf 1903) (.leaf 1904))))) (.leaf 1905))))))) (.branch 202 (.leaf 1906) (.branch 207 (.leaf 1907) (.branch 227 (.leaf 1908) (.branch 242 (.leaf 1909) (.leaf 1910)))))) (.branch 227 (.leaf 1911) (.branch 229 (.leaf 1912) (.branch 225 (.leaf 1913) (.branch 226 (.leaf 1914) (.branch 231 (.leaf 1915) (.branch 230 (.leaf 1916) (.leaf 1917)))))))) (.branch 196 (.leaf 1918) (.branch 192 (.leaf 1919) (.branch 200 (.leaf 1920) (.branch 204 (.leaf 1921) (.leaf 1922)))))) (.branch 230 (.leaf 1923) (.branch 226 (.leaf 1924) (.branch 222 (.leaf 1925) (.branch 242 (.leaf 1926) (.branch 238 (.leaf 1927) (.leaf 1928))))))) (.branch 260 (.leaf 1929) (.leaf 1930))))))))
def stem : List Lit := [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, false), (259, true), (246, true), (213, true), (212, false), (224, false), (220, false)]
def guard1 : List Lit := stem ++ [(216, true)]
def guard2 : List Lit := stem ++ [(216, false)]
def guard3 : List Lit := guard2 ++ [(232, true)]
def guard4 : List Lit := guard2 ++ [(232, false)]
def guard5 : List Lit := guard4 ++ [(228, true)]
def guard6 : List Lit := guard4 ++ [(228, false)]
def guard7 : List Lit := guard6 ++ [(248, true)]
def guard8 : List Lit := guard6 ++ [(248, false)]
def guard9 : List Lit := guard8 ++ [(252, true)]
def guard10 : List Lit := guard8 ++ [(252, false)]
def guard11 : List Lit := guard10 ++ [(256, true)]
def guard12 : List Lit := guard11 ++ [(218, true)]
def guard13 : List Lit := guard12 ++ [(188, true)]
def guard14 : List Lit := guard13 ++ [(235, true)]
def guard15 : List Lit := guard14 ++ [(197, true)]
def guard16 : List Lit := guard15 ++ [(230, true)]
def guard17 : List Lit := guard15 ++ [(230, false)]
def guard18 : List Lit := guard17 ++ [(254, true)]
def guard19 : List Lit := guard17 ++ [(254, false)]
def guard20 : List Lit := guard19 ++ [(242, true)]
def guard21 : List Lit := guard19 ++ [(242, false)]
def guard22 : List Lit := guard21 ++ [(227, true)]
def guard23 : List Lit := guard21 ++ [(227, false)]
def guard24 : List Lit := guard23 ++ [(260, true)]
def guard25 : List Lit := guard23 ++ [(260, false)]
def guard26 : List Lit := guard25 ++ [(245, true)]
def guard27 : List Lit := guard26 ++ [(122, true)]
def guard28 : List Lit := guard26 ++ [(122, false)]
def guard29 : List Lit := guard28 ++ [(140, true)]
def guard30 : List Lit := guard28 ++ [(140, false)]
def guard31 : List Lit := guard30 ++ [(194, true)]
def guard32 : List Lit := guard31 ++ [(183, true)]
def guard33 : List Lit := guard31 ++ [(183, false)]
def guard34 : List Lit := guard33 ++ [(199, true)]
def guard35 : List Lit := guard34 ++ [(150, true)]
def guard36 : List Lit := guard34 ++ [(150, false)]
def guard37 : List Lit := guard36 ++ [(160, true)]
def guard38 : List Lit := guard36 ++ [(160, false)]
def guard39 : List Lit := guard38 ++ [(250, true)]
def guard40 : List Lit := guard39 ++ [(165, true)]
def guard41 : List Lit := guard39 ++ [(165, false)]
def guard42 : List Lit := guard41 ++ [(155, true)]
def guard43 : List Lit := guard42 ++ [(171, true)]
def guard44 : List Lit := guard43 ++ [(146, true)]
def guard45 : List Lit := guard43 ++ [(146, false)]
def guard46 : List Lit := guard45 ++ [(147, true)]
def guard47 : List Lit := guard46 ++ [(137, true)]
def guard48 : List Lit := guard47 ++ [(156, true)]
def guard49 : List Lit := guard47 ++ [(156, false)]
def guard50 : List Lit := guard49 ++ [(226, true)]
def guard51 : List Lit := guard49 ++ [(226, false)]
def guard52 : List Lit := guard46 ++ [(137, false)]
def guard53 : List Lit := guard52 ++ [(193, true)]
def guard54 : List Lit := guard52 ++ [(193, false)]
def guard55 : List Lit := guard45 ++ [(147, false)]
def guard56 : List Lit := guard42 ++ [(171, false)]
def guard57 : List Lit := guard56 ++ [(147, true)]
def guard58 : List Lit := guard56 ++ [(147, false)]
def guard59 : List Lit := guard41 ++ [(155, false)]
def guard60 : List Lit := guard38 ++ [(250, false)]
def guard61 : List Lit := guard33 ++ [(199, false)]
def guard62 : List Lit := guard61 ++ [(207, true)]
def guard63 : List Lit := guard61 ++ [(207, false)]
def guard64 : List Lit := guard30 ++ [(194, false)]
def guard65 : List Lit := guard64 ++ [(185, true)]
def guard66 : List Lit := guard64 ++ [(185, false)]
def guard67 : List Lit := guard25 ++ [(245, false)]
def guard68 : List Lit := guard14 ++ [(197, false)]
def guard69 : List Lit := guard68 ++ [(202, true)]
def guard70 : List Lit := guard68 ++ [(202, false)]
def guard71 : List Lit := guard70 ++ [(207, true)]
def guard72 : List Lit := guard70 ++ [(207, false)]
def guard73 : List Lit := guard72 ++ [(227, true)]
def guard74 : List Lit := guard72 ++ [(227, false)]
def guard75 : List Lit := guard74 ++ [(242, true)]
def guard76 : List Lit := guard74 ++ [(242, false)]
def guard77 : List Lit := guard13 ++ [(235, false)]
def guard78 : List Lit := guard77 ++ [(227, true)]
def guard79 : List Lit := guard77 ++ [(227, false)]
def guard80 : List Lit := guard79 ++ [(229, true)]
def guard81 : List Lit := guard79 ++ [(229, false)]
def guard82 : List Lit := guard81 ++ [(225, true)]
def guard83 : List Lit := guard81 ++ [(225, false)]
def guard84 : List Lit := guard83 ++ [(226, true)]
def guard85 : List Lit := guard83 ++ [(226, false)]
def guard86 : List Lit := guard85 ++ [(231, true)]
def guard87 : List Lit := guard85 ++ [(231, false)]
def guard88 : List Lit := guard87 ++ [(230, true)]
def guard89 : List Lit := guard87 ++ [(230, false)]
def guard90 : List Lit := guard12 ++ [(188, false)]
def guard91 : List Lit := guard90 ++ [(196, true)]
def guard92 : List Lit := guard90 ++ [(196, false)]
def guard93 : List Lit := guard92 ++ [(192, true)]
def guard94 : List Lit := guard92 ++ [(192, false)]
def guard95 : List Lit := guard94 ++ [(200, true)]
def guard96 : List Lit := guard94 ++ [(200, false)]
def guard97 : List Lit := guard96 ++ [(204, true)]
def guard98 : List Lit := guard96 ++ [(204, false)]
def guard99 : List Lit := guard11 ++ [(218, false)]
def guard100 : List Lit := guard99 ++ [(230, true)]
def guard101 : List Lit := guard99 ++ [(230, false)]
def guard102 : List Lit := guard101 ++ [(226, true)]
def guard103 : List Lit := guard101 ++ [(226, false)]
def guard104 : List Lit := guard103 ++ [(222, true)]
def guard105 : List Lit := guard103 ++ [(222, false)]
def guard106 : List Lit := guard105 ++ [(242, true)]
def guard107 : List Lit := guard105 ++ [(242, false)]
def guard108 : List Lit := guard107 ++ [(238, true)]
def guard109 : List Lit := guard107 ++ [(238, false)]
def guard110 : List Lit := guard10 ++ [(256, false)]
def guard111 : List Lit := guard110 ++ [(260, true)]
def guard112 : List Lit := guard110 ++ [(260, false)]

def canonical : List (Nat × List Lit) := [
  (1874, guard1),
  (1875, guard3),
  (1876, guard5),
  (1877, guard7),
  (1878, guard9),
  (1879, guard16),
  (1880, guard18),
  (1881, guard20),
  (1882, guard22),
  (1883, guard24),
  (1884, guard27),
  (1885, guard29),
  (1886, guard32),
  (1887, guard35),
  (1888, guard37),
  (1889, guard40),
  (1890, guard44),
  (1891, guard48),
  (1892, guard50),
  (1893, guard51),
  (1894, guard53),
  (1895, guard54),
  (1896, guard55),
  (1897, guard57),
  (1898, guard58),
  (1899, guard59),
  (1900, guard60),
  (1901, guard62),
  (1902, guard63),
  (1903, guard65),
  (1904, guard66),
  (1905, guard67),
  (1906, guard69),
  (1907, guard71),
  (1908, guard73),
  (1909, guard75),
  (1910, guard76),
  (1911, guard78),
  (1912, guard80),
  (1913, guard82),
  (1914, guard84),
  (1915, guard86),
  (1916, guard88),
  (1917, guard89),
  (1918, guard91),
  (1919, guard93),
  (1920, guard95),
  (1921, guard97),
  (1922, guard98),
  (1923, guard100),
  (1924, guard102),
  (1925, guard104),
  (1926, guard106),
  (1927, guard108),
  (1928, guard109),
  (1929, guard111),
  (1930, guard112)
]

theorem exact_rows : rows decision stem = canonical := rfl

theorem excluded (f : Nat → Bool) (h : ∀ row ∈ canonical, ¬Holds f row.2) : ¬Holds f stem :=
  blocked decision f stem (by simpa only [exact_rows] using h)
#print axioms excluded
end Cut1874

namespace Cut1824

def decision : Tree := (.branch 229 (.leaf 1824) (.branch 233 (.branch 244 (.leaf 1825) (.branch 242 (.branch 205 (.leaf 1826) (.branch 211 (.branch 190 (.leaf 1827) (.branch 195 (.leaf 1828) (.branch 200 (.leaf 1829) (.branch 210 (.leaf 1830) (.branch 220 (.leaf 1831) (.branch 215 (.branch 177 (.leaf 1832) (.branch 183 (.branch 216 (.leaf 1833) (.branch 228 (.leaf 1834) (.branch 234 (.leaf 1835) (.branch 252 (.leaf 1836) (.branch 231 (.branch 196 (.leaf 1837) (.branch 192 (.leaf 1838) (.branch 212 (.branch 178 (.branch 157 (.leaf 1839) (.branch 181 (.branch 194 (.branch 156 (.leaf 1840) (.branch 174 (.leaf 1841) (.leaf 1842))) (.branch 186 (.leaf 1843) (.leaf 1844))) (.leaf 1845))) (.branch 185 (.leaf 1846) (.branch 248 (.leaf 1847) (.leaf 1848)))) (.branch 236 (.leaf 1849) (.leaf 1850))))) (.leaf 1851)))))) (.branch 201 (.leaf 1852) (.branch 231 (.leaf 1853) (.leaf 1854))))) (.branch 230 (.leaf 1855) (.leaf 1856)))))))) (.branch 220 (.leaf 1857) (.branch 214 (.leaf 1858) (.branch 223 (.leaf 1859) (.branch 232 (.leaf 1860) (.branch 235 (.leaf 1861) (.leaf 1862)))))))) (.branch 248 (.leaf 1863) (.branch 250 (.leaf 1864) (.branch 239 (.leaf 1865) (.branch 252 (.leaf 1866) (.leaf 1867))))))) (.branch 237 (.leaf 1868) (.leaf 1869))))
def stem : List Lit := [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, false), (247, false), (249, false), (251, false), (253, false), (257, false), (255, false), (259, true), (213, false), (221, false), (217, false), (225, false)]
def guard1 : List Lit := stem ++ [(229, true)]
def guard2 : List Lit := stem ++ [(229, false)]
def guard3 : List Lit := guard2 ++ [(233, true)]
def guard4 : List Lit := guard3 ++ [(244, true)]
def guard5 : List Lit := guard3 ++ [(244, false)]
def guard6 : List Lit := guard5 ++ [(242, true)]
def guard7 : List Lit := guard6 ++ [(205, true)]
def guard8 : List Lit := guard6 ++ [(205, false)]
def guard9 : List Lit := guard8 ++ [(211, true)]
def guard10 : List Lit := guard9 ++ [(190, true)]
def guard11 : List Lit := guard9 ++ [(190, false)]
def guard12 : List Lit := guard11 ++ [(195, true)]
def guard13 : List Lit := guard11 ++ [(195, false)]
def guard14 : List Lit := guard13 ++ [(200, true)]
def guard15 : List Lit := guard13 ++ [(200, false)]
def guard16 : List Lit := guard15 ++ [(210, true)]
def guard17 : List Lit := guard15 ++ [(210, false)]
def guard18 : List Lit := guard17 ++ [(220, true)]
def guard19 : List Lit := guard17 ++ [(220, false)]
def guard20 : List Lit := guard19 ++ [(215, true)]
def guard21 : List Lit := guard20 ++ [(177, true)]
def guard22 : List Lit := guard20 ++ [(177, false)]
def guard23 : List Lit := guard22 ++ [(183, true)]
def guard24 : List Lit := guard23 ++ [(216, true)]
def guard25 : List Lit := guard23 ++ [(216, false)]
def guard26 : List Lit := guard25 ++ [(228, true)]
def guard27 : List Lit := guard25 ++ [(228, false)]
def guard28 : List Lit := guard27 ++ [(234, true)]
def guard29 : List Lit := guard27 ++ [(234, false)]
def guard30 : List Lit := guard29 ++ [(252, true)]
def guard31 : List Lit := guard29 ++ [(252, false)]
def guard32 : List Lit := guard31 ++ [(231, true)]
def guard33 : List Lit := guard32 ++ [(196, true)]
def guard34 : List Lit := guard32 ++ [(196, false)]
def guard35 : List Lit := guard34 ++ [(192, true)]
def guard36 : List Lit := guard34 ++ [(192, false)]
def guard37 : List Lit := guard36 ++ [(212, true)]
def guard38 : List Lit := guard37 ++ [(178, true)]
def guard39 : List Lit := guard38 ++ [(157, true)]
def guard40 : List Lit := guard38 ++ [(157, false)]
def guard41 : List Lit := guard40 ++ [(181, true)]
def guard42 : List Lit := guard41 ++ [(194, true)]
def guard43 : List Lit := guard42 ++ [(156, true)]
def guard44 : List Lit := guard42 ++ [(156, false)]
def guard45 : List Lit := guard44 ++ [(174, true)]
def guard46 : List Lit := guard44 ++ [(174, false)]
def guard47 : List Lit := guard41 ++ [(194, false)]
def guard48 : List Lit := guard47 ++ [(186, true)]
def guard49 : List Lit := guard47 ++ [(186, false)]
def guard50 : List Lit := guard40 ++ [(181, false)]
def guard51 : List Lit := guard37 ++ [(178, false)]
def guard52 : List Lit := guard51 ++ [(185, true)]
def guard53 : List Lit := guard51 ++ [(185, false)]
def guard54 : List Lit := guard53 ++ [(248, true)]
def guard55 : List Lit := guard53 ++ [(248, false)]
def guard56 : List Lit := guard36 ++ [(212, false)]
def guard57 : List Lit := guard56 ++ [(236, true)]
def guard58 : List Lit := guard56 ++ [(236, false)]
def guard59 : List Lit := guard31 ++ [(231, false)]
def guard60 : List Lit := guard22 ++ [(183, false)]
def guard61 : List Lit := guard60 ++ [(201, true)]
def guard62 : List Lit := guard60 ++ [(201, false)]
def guard63 : List Lit := guard62 ++ [(231, true)]
def guard64 : List Lit := guard62 ++ [(231, false)]
def guard65 : List Lit := guard19 ++ [(215, false)]
def guard66 : List Lit := guard65 ++ [(230, true)]
def guard67 : List Lit := guard65 ++ [(230, false)]
def guard68 : List Lit := guard8 ++ [(211, false)]
def guard69 : List Lit := guard68 ++ [(220, true)]
def guard70 : List Lit := guard68 ++ [(220, false)]
def guard71 : List Lit := guard70 ++ [(214, true)]
def guard72 : List Lit := guard70 ++ [(214, false)]
def guard73 : List Lit := guard72 ++ [(223, true)]
def guard74 : List Lit := guard72 ++ [(223, false)]
def guard75 : List Lit := guard74 ++ [(232, true)]
def guard76 : List Lit := guard74 ++ [(232, false)]
def guard77 : List Lit := guard76 ++ [(235, true)]
def guard78 : List Lit := guard76 ++ [(235, false)]
def guard79 : List Lit := guard5 ++ [(242, false)]
def guard80 : List Lit := guard79 ++ [(248, true)]
def guard81 : List Lit := guard79 ++ [(248, false)]
def guard82 : List Lit := guard81 ++ [(250, true)]
def guard83 : List Lit := guard81 ++ [(250, false)]
def guard84 : List Lit := guard83 ++ [(239, true)]
def guard85 : List Lit := guard83 ++ [(239, false)]
def guard86 : List Lit := guard85 ++ [(252, true)]
def guard87 : List Lit := guard85 ++ [(252, false)]
def guard88 : List Lit := guard2 ++ [(233, false)]
def guard89 : List Lit := guard88 ++ [(237, true)]
def guard90 : List Lit := guard88 ++ [(237, false)]

def canonical : List (Nat × List Lit) := [
  (1824, guard1),
  (1825, guard4),
  (1826, guard7),
  (1827, guard10),
  (1828, guard12),
  (1829, guard14),
  (1830, guard16),
  (1831, guard18),
  (1832, guard21),
  (1833, guard24),
  (1834, guard26),
  (1835, guard28),
  (1836, guard30),
  (1837, guard33),
  (1838, guard35),
  (1839, guard39),
  (1840, guard43),
  (1841, guard45),
  (1842, guard46),
  (1843, guard48),
  (1844, guard49),
  (1845, guard50),
  (1846, guard52),
  (1847, guard54),
  (1848, guard55),
  (1849, guard57),
  (1850, guard58),
  (1851, guard59),
  (1852, guard61),
  (1853, guard63),
  (1854, guard64),
  (1855, guard66),
  (1856, guard67),
  (1857, guard69),
  (1858, guard71),
  (1859, guard73),
  (1860, guard75),
  (1861, guard77),
  (1862, guard78),
  (1863, guard80),
  (1864, guard82),
  (1865, guard84),
  (1866, guard86),
  (1867, guard87),
  (1868, guard89),
  (1869, guard90)
]

theorem exact_rows : rows decision stem = canonical := rfl

theorem excluded (f : Nat → Bool) (h : ∀ row ∈ canonical, ¬Holds f row.2) : ¬Holds f stem :=
  blocked decision f stem (by simpa only [exact_rows] using h)
#print axioms excluded
end Cut1824

namespace Cut2179

def decision : Tree := (.branch 242 (.leaf 2179) (.branch 250 (.leaf 2180) (.branch 254 (.leaf 2181) (.leaf 2182))))
def stem : List Lit := [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, false), (259, true), (246, false), (244, false), (248, false), (252, true), (218, false), (210, false), (214, false), (222, false), (230, false), (234, false), (238, false)]
def guard1 : List Lit := stem ++ [(242, true)]
def guard2 : List Lit := stem ++ [(242, false)]
def guard3 : List Lit := guard2 ++ [(250, true)]
def guard4 : List Lit := guard2 ++ [(250, false)]
def guard5 : List Lit := guard4 ++ [(254, true)]
def guard6 : List Lit := guard4 ++ [(254, false)]

def canonical : List (Nat × List Lit) := [
  (2179, guard1),
  (2180, guard3),
  (2181, guard5),
  (2182, guard6)
]

theorem exact_rows : rows decision stem = canonical := rfl

theorem excluded (f : Nat → Bool) (h : ∀ row ∈ canonical, ¬Holds f row.2) : ¬Holds f stem :=
  blocked decision f stem (by simpa only [exact_rows] using h)
#print axioms excluded
end Cut2179

namespace Cut1813

def decision : Tree := (.branch 225 (.leaf 1813) (.branch 237 (.leaf 1814) (.leaf 1815)))
def stem : List Lit := [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, false), (247, false), (249, false), (251, false), (253, false), (257, false), (255, true), (229, false), (244, true), (221, false), (217, false)]
def guard1 : List Lit := stem ++ [(225, true)]
def guard2 : List Lit := stem ++ [(225, false)]
def guard3 : List Lit := guard2 ++ [(237, true)]
def guard4 : List Lit := guard2 ++ [(237, false)]

def canonical : List (Nat × List Lit) := [
  (1813, guard1),
  (1814, guard3),
  (1815, guard4)
]

theorem exact_rows : rows decision stem = canonical := rfl

theorem excluded (f : Nat → Bool) (h : ∀ row ∈ canonical, ¬Holds f row.2) : ¬Holds f stem :=
  blocked decision f stem (by simpa only [exact_rows] using h)
#print axioms excluded
end Cut1813

namespace Cut1818

def decision : Tree := (.branch 259 (.leaf 1818) (.leaf 1819))
def stem : List Lit := [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, false), (247, false), (249, false), (251, false), (253, false), (257, false), (255, true), (229, false), (244, false), (250, false), (256, false)]
def guard1 : List Lit := stem ++ [(259, true)]
def guard2 : List Lit := stem ++ [(259, false)]

def canonical : List (Nat × List Lit) := [
  (1818, guard1),
  (1819, guard2)
]

theorem exact_rows : rows decision stem = canonical := rfl

theorem excluded (f : Nat → Bool) (h : ∀ row ∈ canonical, ¬Holds f row.2) : ¬Holds f stem :=
  blocked decision f stem (by simpa only [exact_rows] using h)
#print axioms excluded
end Cut1818

end W117SharedFrontiers
