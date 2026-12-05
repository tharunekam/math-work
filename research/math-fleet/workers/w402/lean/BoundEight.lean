import RowCertificate

namespace W402.Bound8

open SimpleGraph

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def row0 : SearchRow :=
  ⟨8,[(2,0),(2,1),(3,0),(3,2),(4,3),(5,3),(5,4),(6,4),(7,6)],5,[3,4],[.ring 5 0 [5,3,2,0],.ring 5 1 [5,3,2,1],.ring 5 2 [5,3,0,2],.previous 0,.previous 0,.previous 0,.ring 5 6 [5,3,4,6],.ring 5 7 [5,4,6,7]]⟩

private def row1 : SearchRow :=
  ⟨7,[(2,0),(2,1),(3,0),(3,2),(4,3),(5,3),(5,4),(6,4)],6,[1,4],[.ring 6 0 [6,4,3,0],.previous 0,.ring 6 2 [6,4,3,2],.ring 6 3 [6,4,5,3],.previous 0,.ring 6 5 [6,4,3,5],.previous 0,.previous 0]⟩

private def row2 : SearchRow :=
  ⟨8,[(2,0),(2,1),(3,0),(3,2),(4,3),(5,1),(5,4),(6,4),(6,5),(7,6)],7,[2,6],[.ring 7 0 [7,6,4,5,1,2,3,0],.ring 7 1 [7,6,5,1],.previous 0,.ring 7 3 [7,6,4,3],.ring 7 4 [7,6,5,1,2,0,3,4],.ring 7 5 [7,6,4,3,0,2,1,5],.previous 0,.previous 0]⟩

private def row3 : SearchRow :=
  ⟨7,[(2,0),(2,1),(3,0),(3,2),(4,3),(5,1),(5,4),(6,4),(6,5)],6,[4,5],[.ring 6 0 [6,4,3,0],.ring 6 1 [6,4,5,1],.ring 6 2 [6,4,3,2],.copy 1 [0,1,2,3,4,6,5],.previous 0,.previous 0,.previous 0,.previous 2]⟩

private def row4 : SearchRow :=
  ⟨8,[(2,0),(2,1),(3,0),(3,2),(4,3),(5,4),(6,4),(6,5),(7,5)],6,[4,5],[.ring 6 0 [6,4,3,0],.copy 3 [0,1,2,3,4,6,5],.ring 6 2 [6,4,3,2],.copy 1 [0,1,2,3,4,6,5],.previous 0,.previous 0,.previous 0,.ring 6 7 [6,4,5,7]]⟩

private def row5 : SearchRow :=
  ⟨7,[(2,0),(2,1),(3,0),(3,2),(4,3),(5,4),(6,4),(6,5)],5,[4,6],[.ring 5 0 [5,4,3,0],.previous 3,.ring 5 2 [5,4,3,2],.previous 1,.previous 0,.previous 0,.previous 0,.previous 4]⟩

private def row6 : SearchRow :=
  ⟨8,[(2,0),(2,1),(3,0),(3,2),(4,3),(5,4),(6,4),(7,5)],6,[1,4],[.ring 6 0 [6,4,3,0],.previous 0,.ring 6 2 [6,4,3,2],.copy 1 [0,1,2,3,4,6,5],.previous 0,.copy 5 [0,1,2,3,4,5,6],.previous 0,.ring 6 7 [6,4,5,7]]⟩

private def row7 : SearchRow :=
  ⟨7,[(2,0),(2,1),(3,0),(3,2),(4,3),(5,4),(6,4)],5,[1,4],[.ring 5 0 [5,4,3,0],.previous 0,.ring 5 2 [5,4,3,2],.previous 1,.previous 0,.previous 0,.previous 5,.previous 6]⟩

private def row8 : SearchRow :=
  ⟨6,[(2,0),(2,1),(3,0),(3,2),(4,3),(5,4)],4,[3,5],[.ring 4 0 [4,3,2,0],.ring 4 1 [4,3,2,1],.ring 4 2 [4,3,0,2],.previous 0,.previous 0,.previous 0,.previous 7]⟩

private def row9 : SearchRow :=
  ⟨5,[(2,0),(2,1),(3,0),(3,2),(4,3)],4,[0,3],[.previous 0,.ring 4 1 [4,3,2,1],.ring 4 2 [4,3,0,2],.previous 0,.previous 0,.previous 8]⟩

private def row10 : SearchRow :=
  ⟨4,[(2,0),(2,1),(3,0),(3,2)],3,[0,2],[.previous 0,.ring 3 1 [3,0,2,1],.previous 0,.previous 0,.previous 9]⟩

private def row11 : SearchRow :=
  ⟨8,[(2,0),(3,0),(3,2),(4,1),(4,2),(5,3),(6,1),(6,4),(6,5),(7,5)],7,[1,5],[.ring 7 0 [7,5,3,0],.previous 0,.ring 7 2 [7,5,3,2],.ring 7 3 [7,5,6,1,4,2,0,3],.ring 7 4 [7,5,6,4],.previous 0,.ring 7 6 [7,5,3,0,2,4,1,6],.previous 0]⟩

private def row12 : SearchRow :=
  ⟨8,[(2,0),(3,0),(3,2),(4,1),(4,2),(5,3),(6,4),(6,5),(7,1),(7,5)],6,[4,5],[.ring 6 0 [6,4,1,7,5,3,2,0],.previous 11,.ring 6 2 [6,4,1,7,5,3,0,2],.ring 6 3 [6,4,2,3],.previous 0,.previous 0,.previous 0,.ring 6 7 [6,4,1,7]]⟩

private def row13 : SearchRow :=
  ⟨8,[(2,0),(3,0),(3,2),(4,1),(4,2),(5,3),(6,4),(6,5),(7,5)],1,[4],[.ring 1 0 [1,4,2,0],.previous 0,.copy 10 [0,1,2,3],.copy 10 [0,1,3,2],.previous 0,.ring 1 5 [1,4,6,5],.previous 11,.previous 12]⟩

private def row14 : SearchRow :=
  ⟨7,[(2,0),(3,0),(3,2),(4,1),(4,2),(5,3),(6,4),(6,5)],5,[3,6],[.ring 5 0 [5,3,2,0],.ring 5 1 [5,6,4,1],.ring 5 2 [5,3,0,2],.previous 0,.ring 5 4 [5,3,2,4],.previous 0,.previous 0,.previous 13]⟩

private def row15 : SearchRow :=
  ⟨8,[(2,0),(3,0),(3,2),(4,2),(5,3),(6,4),(6,5),(7,4)],5,[3,6],[.ring 5 0 [5,3,2,0],.copy 14 [0,1,3,2,5,4,6],.ring 5 2 [5,3,0,2],.previous 0,.ring 5 4 [5,3,2,4],.previous 0,.previous 0,.ring 5 7 [5,6,4,7]]⟩

private def row16 : SearchRow :=
  ⟨7,[(2,0),(3,0),(3,2),(4,2),(5,3),(6,4),(6,5)],4,[2,6],[.ring 4 0 [4,2,3,0],.previous 14,.previous 0,.ring 4 3 [4,2,0,3],.previous 0,.ring 4 5 [4,2,3,5],.previous 0,.previous 15]⟩

private def row17 : SearchRow :=
  ⟨8,[(2,0),(3,0),(3,2),(4,1),(4,2),(5,1),(5,3),(6,1),(6,4),(7,5)],6,[1,4],[.ring 6 0 [6,4,2,0],.previous 0,.ring 6 2 [6,1,4,2],.ring 6 3 [6,1,5,3],.previous 0,.copy 16 [0,1,2,3,4,5,6],.previous 0,.ring 6 7 [6,1,4,2,0,3,5,7]]⟩

private def row18 : SearchRow :=
  ⟨8,[(2,0),(3,0),(3,2),(4,1),(4,2),(5,1),(5,3),(6,2),(6,4),(7,5)],6,[2,4],[.ring 6 0 [6,2,3,0],.previous 17,.previous 0,.ring 6 3 [6,2,0,3],.previous 0,.copy 16 [0,1,2,3,4,5,6],.previous 0,.copy 16 [0,1,2,3,6,5,7]]⟩

private def row19 : SearchRow :=
  ⟨8,[(2,0),(3,0),(3,2),(4,1),(4,2),(5,1),(5,3),(6,4),(7,5)],6,[4,7],[.ring 6 0 [6,4,2,0],.previous 17,.previous 18,.ring 6 3 [6,4,2,3],.previous 0,.copy 16 [0,1,2,3,4,5,6],.previous 0,.previous 0]⟩

private def row20 : SearchRow :=
  ⟨8,[(2,0),(3,0),(3,2),(4,1),(4,2),(5,3),(6,4),(7,5)],5,[3,7],[.ring 5 0 [5,3,2,0],.previous 19,.ring 5 2 [5,3,0,2],.previous 0,.ring 5 4 [5,3,2,4],.previous 0,.copy 16 [0,1,2,3,4,5,6],.previous 0]⟩

private def row21 : SearchRow :=
  ⟨8,[(2,0),(3,0),(3,2),(4,2),(5,3),(6,4),(7,5)],4,[2,6],[.ring 4 0 [4,2,3,0],.previous 20,.previous 0,.ring 4 3 [4,2,0,3],.previous 0,.ring 4 5 [4,2,3,5],.previous 0,.copy 16 [0,1,2,3,4,5,7]]⟩

private def row22 : SearchRow :=
  ⟨7,[(2,0),(3,0),(3,2),(4,2),(5,3),(6,4)],5,[1,3],[.ring 5 0 [5,3,2,0],.previous 0,.ring 5 2 [5,3,0,2],.previous 0,.ring 5 4 [5,3,2,4],.previous 0,.previous 16,.previous 21]⟩

private def row23 : SearchRow :=
  ⟨6,[(2,0),(3,0),(3,2),(4,2),(5,3)],4,[1,2],[.ring 4 0 [4,2,3,0],.previous 0,.previous 0,.ring 4 3 [4,2,0,3],.previous 0,.ring 4 5 [4,2,3,5],.previous 22]⟩

private def row24 : SearchRow :=
  ⟨5,[(2,0),(3,0),(3,2),(4,2)],3,[0,2],[.previous 0,.copy 10 [0,1,3,2],.previous 0,.previous 0,.ring 3 4 [3,0,2,4],.previous 23]⟩

private def row25 : SearchRow :=
  ⟨4,[(2,0),(3,0),(3,2)],2,[0,3],[.previous 0,.previous 10,.previous 0,.previous 0,.previous 24]⟩

private def row26 : SearchRow :=
  ⟨8,[(2,0),(3,1),(3,2),(4,3),(5,0),(5,4),(6,4),(6,5),(7,6)],7,[2,6],[.ring 7 0 [7,6,5,0],.ring 7 1 [7,6,4,5,0,2,3,1],.previous 0,.ring 7 3 [7,6,4,3],.ring 7 4 [7,6,5,4],.ring 7 5 [7,6,4,5],.previous 0,.previous 0]⟩

private def row27 : SearchRow :=
  ⟨7,[(2,0),(3,1),(3,2),(4,3),(5,0),(5,4),(6,4),(6,5)],6,[4,5],[.copy 25 [0,1,5,6],.ring 6 1 [6,4,3,1],.ring 6 2 [6,4,3,2],.ring 6 3 [6,5,4,3],.previous 0,.previous 0,.previous 0,.previous 26]⟩

private def row28 : SearchRow :=
  ⟨8,[(2,0),(3,1),(3,2),(4,1),(4,3),(5,0),(5,4),(6,5)],6,[5,7],[.copy 25 [0,1,5,6],.ring 6 1 [6,5,4,1],.ring 6 2 [6,5,0,2],.ring 6 3 [6,5,4,3],.copy 27 [0,1,2,3,4,5,6],.previous 0,.previous 0,.previous 0]⟩

private def row29 : SearchRow :=
  ⟨8,[(2,0),(3,1),(3,2),(4,3),(5,0),(5,4),(6,5),(7,6)],4,[3,5],[.copy 25 [0,1,4,5],.previous 28,.ring 4 2 [4,5,0,2],.previous 0,.previous 0,.previous 0,.copy 27 [0,1,2,3,4,5,6],.ring 4 7 [4,5,6,7]]⟩

private def row30 : SearchRow :=
  ⟨7,[(2,0),(3,1),(3,2),(4,3),(5,0),(5,4),(6,5)],6,[1,5],[.copy 25 [0,1,5,6],.previous 0,.ring 6 2 [6,5,0,2],.ring 6 3 [6,5,4,3],.previous 27,.previous 0,.previous 0,.previous 29]⟩

private def row31 : SearchRow :=
  ⟨6,[(2,0),(3,1),(3,2),(4,3),(5,0),(5,4)],5,[0,4],[.previous 0,.ring 5 1 [5,4,3,1],.copy 25 [0,1,2,5],.ring 5 3 [5,0,2,3],.previous 0,.previous 0,.previous 30]⟩

private def row32 : SearchRow :=
  ⟨8,[(2,0),(3,1),(3,2),(4,3),(5,0),(5,1),(6,4),(6,5),(7,5),(7,6)],7,[5,6],[.copy 25 [0,1,5,7],.ring 7 1 [7,6,4,3,2,0,5,1],.ring 7 2 [7,5,0,2],.copy 31 [0,1,2,3,7,5],.ring 7 4 [7,5,6,4],.previous 0,.previous 0,.previous 0]⟩

private def row33 : SearchRow :=
  ⟨8,[(2,0),(3,1),(3,2),(4,2),(4,3),(5,0),(5,1),(6,4),(6,5),(7,6)],7,[4,6],[.ring 7 0 [7,6,4,2,3,1,5,0],.ring 7 1 [7,6,4,3,2,0,5,1],.ring 7 2 [7,6,4,2],.ring 7 3 [7,6,4,2,0,5,1,3],.previous 0,.previous 32,.previous 0,.previous 0]⟩

private def row34 : SearchRow :=
  ⟨8,[(2,0),(3,1),(3,2),(4,3),(5,0),(5,1),(6,4),(6,5),(7,6)],2,[0,3],[.previous 0,.ring 2 1 [2,0,5,1],.previous 0,.previous 0,.previous 33,.copy 25 [0,1,2,5],.ring 2 6 [2,0,5,6],.ring 2 7 [2,0,5,1,3,4,6,7]]⟩

private def row35 : SearchRow :=
  ⟨8,[(2,0),(3,1),(4,3),(5,0),(6,4),(6,5),(7,1),(7,5),(7,6)],2,[0,3],[.previous 0,.ring 2 1 [2,0,5,7,6,4,3,1],.previous 0,.previous 0,.ring 2 4 [2,0,5,6,7,1,3,4],.copy 25 [0,1,2,5],.copy 31 [0,1,5,7,6,2],.copy 31 [0,1,2,7,6,5]]⟩

private def row36 : SearchRow :=
  ⟨8,[(2,0),(3,1),(3,2),(4,3),(5,0),(6,4),(6,5),(7,5),(7,6)],7,[5,6],[.copy 25 [0,1,5,7],.previous 35,.ring 7 2 [7,5,0,2],.copy 31 [0,1,2,3,7,5],.ring 7 4 [7,5,6,4],.previous 0,.previous 0,.previous 0]⟩

private def row37 : SearchRow :=
  ⟨8,[(2,0),(3,1),(3,2),(4,3),(5,0),(6,4),(6,5),(7,6)],5,[0,6],[.previous 0,.previous 34,.copy 25 [0,1,2,5],.ring 5 3 [5,0,2,3],.copy 31 [0,1,2,3,4,5],.previous 0,.previous 0,.previous 36]⟩

private def row38 : SearchRow :=
  ⟨7,[(2,0),(3,1),(3,2),(4,3),(5,0),(6,4),(6,5)],6,[4,5],[.copy 31 [0,1,2,3,4,6],.ring 6 1 [6,4,3,1],.ring 6 2 [6,4,3,2],.copy 31 [0,1,2,3,6,5],.previous 0,.previous 0,.previous 0,.previous 37]⟩

private def row39 : SearchRow :=
  ⟨8,[(2,0),(3,1),(3,2),(4,1),(4,3),(5,0),(6,1),(6,5),(7,6)],2,[0,3],[.previous 0,.ring 2 1 [2,3,4,1],.previous 0,.previous 0,.ring 2 4 [2,3,1,4],.copy 25 [0,1,2,5],.ring 2 6 [2,0,5,6],.copy 31 [0,1,5,6,7,2]]⟩

private def row40 : SearchRow :=
  ⟨8,[(2,0),(3,1),(3,2),(4,2),(4,3),(5,0),(6,1),(6,5),(7,6)],4,[2,3],[.copy 25 [0,1,2,4],.previous 39,.previous 0,.previous 0,.previous 0,.copy 31 [0,1,2,3,4,5],.copy 38 [0,1,2,3,4,5,6],.copy 38 [0,1,5,6,7,2,4]]⟩

private def row41 : SearchRow :=
  ⟨8,[(2,0),(3,1),(3,2),(4,3),(5,0),(6,1),(6,5),(7,6)],4,[3,7],[.ring 4 0 [4,3,2,0],.previous 39,.previous 40,.previous 0,.previous 0,.copy 31 [0,1,2,3,4,5],.copy 38 [0,1,2,3,4,5,6],.previous 0]⟩

private def row42 : SearchRow :=
  ⟨8,[(2,0),(3,1),(3,2),(4,3),(5,0),(6,5),(7,6)],6,[5,7],[.copy 25 [0,1,5,6],.previous 41,.ring 6 2 [6,5,0,2],.copy 31 [0,1,2,3,6,5],.copy 38 [0,1,2,3,4,5,6],.previous 0,.previous 0,.previous 0]⟩

private def row43 : SearchRow :=
  ⟨7,[(2,0),(3,1),(3,2),(4,3),(5,0),(6,5)],6,[1,5],[.copy 25 [0,1,5,6],.previous 0,.ring 6 2 [6,5,0,2],.copy 31 [0,1,2,3,6,5],.previous 38,.previous 0,.previous 0,.previous 42]⟩

private def row44 : SearchRow :=
  ⟨6,[(2,0),(3,1),(3,2),(4,3),(5,0)],5,[0,1],[.previous 0,.previous 0,.copy 25 [0,1,2,5],.ring 5 3 [5,0,2,3],.previous 31,.previous 0,.previous 43]⟩

private def row45 : SearchRow :=
  ⟨5,[(2,0),(3,1),(3,2),(4,3)],0,[2],[.previous 0,.ring 0 1 [0,2,3,1],.previous 0,.copy 25 [0,1,2,3],.ring 0 4 [0,2,3,4],.previous 44]⟩

private def row46 : SearchRow :=
  ⟨8,[(1,0),(2,0),(3,2),(4,2),(4,3),(5,3),(6,4),(7,5),(7,6)],5,[3,7],[.ring 5 0 [5,3,2,0],.ring 5 1 [5,7,6,4,3,2,0,1],.ring 5 2 [5,3,4,2],.previous 0,.ring 5 4 [5,3,2,4],.previous 0,.ring 5 6 [5,3,4,6],.previous 0]⟩

private def row47 : SearchRow :=
  ⟨8,[(1,0),(2,0),(3,2),(4,2),(4,3),(5,3),(6,4),(7,5)],6,[1,4],[.ring 6 0 [6,4,2,0],.previous 0,.ring 6 2 [6,4,3,2],.ring 6 3 [6,4,2,3],.previous 0,.ring 6 5 [6,4,3,5],.previous 0,.previous 46]⟩

private def row48 : SearchRow :=
  ⟨7,[(1,0),(2,0),(3,2),(4,2),(4,3),(5,3),(6,4)],5,[1,3],[.ring 5 0 [5,3,2,0],.previous 0,.ring 5 2 [5,3,4,2],.previous 0,.ring 5 4 [5,3,2,4],.previous 0,.ring 5 6 [5,3,4,6],.previous 47]⟩

private def row49 : SearchRow :=
  ⟨6,[(1,0),(2,0),(3,2),(4,2),(4,3),(5,3)],4,[2,3],[.copy 25 [0,1,2,4],.copy 45 [0,1,2,4,3],.previous 0,.previous 0,.previous 0,.ring 4 5 [4,2,3,5],.previous 48]⟩

private def row50 : SearchRow :=
  ⟨8,[(1,0),(2,0),(2,1),(3,2),(4,3),(5,3),(5,4),(6,1),(6,4),(7,5)],6,[1,4],[.ring 6 0 [6,1,2,0],.previous 0,.copy 45 [0,1,2,6,4],.ring 6 3 [6,1,2,3],.previous 0,.ring 6 5 [6,4,3,5],.previous 0,.ring 6 7 [6,1,0,2,3,4,5,7]]⟩

private def row51 : SearchRow :=
  ⟨8,[(1,0),(2,0),(2,1),(3,2),(4,3),(5,3),(5,4),(6,4),(7,5)],6,[0,4],[.previous 0,.previous 50,.ring 6 2 [6,4,3,2],.ring 6 3 [6,4,5,3],.previous 0,.ring 6 5 [6,4,3,5],.previous 0,.ring 6 7 [6,4,5,7]]⟩

private def row52 : SearchRow :=
  ⟨7,[(1,0),(2,0),(2,1),(3,2),(4,3),(5,3),(5,4),(6,4)],5,[3,4],[.copy 49 [0,1,5,3,4,2],.ring 5 1 [5,3,2,1],.copy 49 [0,1,2,3,5,4],.previous 0,.previous 0,.previous 0,.ring 5 6 [5,3,4,6],.previous 51]⟩

private def row53 : SearchRow :=
  ⟨6,[(1,0),(2,0),(2,1),(3,2),(4,3),(5,3),(5,4)],4,[3,5],[.copy 49 [0,1,4,3,5,2],.ring 4 1 [4,3,2,1],.previous 49,.previous 0,.previous 0,.previous 0,.previous 52]⟩

private def row54 : SearchRow :=
  ⟨8,[(1,0),(2,0),(3,2),(4,3),(5,3),(6,2),(7,6)],6,[2,7],[.copy 25 [0,1,2,6],.copy 45 [0,1,2,6,7],.previous 0,.copy 49 [0,1,2,3,6,4],.ring 6 4 [6,2,3,4],.ring 6 5 [6,2,3,5],.previous 0,.previous 0]⟩

private def row55 : SearchRow :=
  ⟨7,[(1,0),(2,0),(3,2),(4,3),(5,3),(6,2)],6,[1,2],[.copy 25 [0,1,2,6],.previous 0,.previous 0,.copy 49 [0,1,2,3,6,4],.ring 6 4 [6,2,3,4],.ring 6 5 [6,2,3,5],.previous 0,.previous 54]⟩

private def row56 : SearchRow :=
  ⟨6,[(1,0),(2,0),(3,2),(4,3),(5,3),(5,4)],2,[0,3],[.previous 0,.previous 53,.previous 0,.previous 0,.previous 49,.copy 49 [0,1,2,3,5,4],.previous 55]⟩

private def row57 : SearchRow :=
  ⟨8,[(1,0),(2,0),(2,1),(3,2),(4,3),(5,3),(6,4),(7,5)],4,[3,6],[.copy 55 [0,1,4,3,2,5,6],.ring 4 1 [4,3,2,1],.copy 49 [0,1,2,3,4,5],.previous 0,.previous 0,.copy 56 [0,1,2,3,4,5],.previous 0,.ring 4 7 [4,3,5,7]]⟩

private def row58 : SearchRow :=
  ⟨8,[(1,0),(2,0),(3,2),(4,3),(5,3),(6,4),(7,5)],2,[0,3],[.previous 0,.previous 57,.previous 0,.previous 0,.copy 49 [0,1,2,3,4,5],.copy 49 [0,1,2,3,5,4],.copy 55 [0,1,2,3,4,5,6],.copy 55 [0,1,2,3,4,5,7]]⟩

private def row59 : SearchRow :=
  ⟨7,[(1,0),(2,0),(3,2),(4,3),(5,3),(6,4)],5,[1,3],[.ring 5 0 [5,3,2,0],.previous 0,.copy 49 [0,1,2,3,5,4],.previous 0,.copy 56 [0,1,2,3,4,5],.previous 0,.ring 5 6 [5,3,4,6],.previous 58]⟩

private def row60 : SearchRow :=
  ⟨6,[(1,0),(2,0),(3,2),(4,3),(5,3)],4,[1,3],[.ring 4 0 [4,3,2,0],.previous 0,.previous 49,.previous 0,.previous 0,.previous 56,.previous 59]⟩

private def row61 : SearchRow :=
  ⟨8,[(2,0),(2,1),(3,2),(4,3),(5,3),(5,4),(6,0),(6,4),(7,1)],5,[3,4],[.ring 5 0 [5,3,2,0],.ring 5 1 [5,3,2,1],.ring 5 2 [5,4,3,2],.previous 0,.previous 0,.previous 0,.ring 5 6 [5,3,4,6],.ring 5 7 [5,3,4,6,0,2,1,7]]⟩

private def row62 : SearchRow :=
  ⟨7,[(2,0),(2,1),(3,2),(4,3),(5,3),(5,4),(6,0),(6,4)],1,[2],[.copy 60 [0,1,2,3,4,5],.previous 0,.previous 0,.copy 45 [0,1,2,3,4],.copy 45 [0,1,6,4,3],.ring 1 5 [1,2,3,5],.ring 1 6 [1,2,0,6],.previous 61]⟩

private def row63 : SearchRow :=
  ⟨8,[(2,0),(3,2),(4,3),(5,3),(5,4),(6,0),(6,4),(7,2)],6,[0,4],[.previous 0,.copy 62 [0,1,6,4,3,5,2],.copy 25 [0,1,2,6],.ring 6 3 [6,0,2,3],.previous 0,.ring 6 5 [6,4,3,5],.previous 0,.ring 6 7 [6,0,2,7]]⟩

private def row64 : SearchRow :=
  ⟨7,[(2,0),(3,2),(4,3),(5,3),(5,4),(6,0),(6,4)],2,[0,3],[.previous 0,.previous 62,.previous 0,.previous 0,.ring 2 4 [2,0,6,4],.ring 2 5 [2,3,4,5],.copy 25 [0,1,2,6],.previous 63]⟩

private def row65 : SearchRow :=
  ⟨8,[(2,0),(3,2),(4,3),(5,2),(5,3),(6,0),(6,4),(7,4)],5,[2,3],[.copy 25 [0,1,2,5],.copy 45 [0,1,2,5,3],.previous 0,.previous 0,.copy 64 [0,1,2,3,4,5,6],.previous 0,.ring 5 6 [5,2,0,6],.ring 5 7 [5,3,4,7]]⟩

private def row66 : SearchRow :=
  ⟨8,[(2,0),(3,2),(4,3),(5,3),(6,0),(6,4),(7,4)],5,[1,3],[.ring 5 0 [5,3,2,0],.previous 0,.previous 65,.previous 0,.copy 64 [0,1,2,3,4,5,6],.previous 0,.ring 5 6 [5,3,4,6],.ring 5 7 [5,3,4,7]]⟩

private def row67 : SearchRow :=
  ⟨7,[(2,0),(3,2),(4,3),(5,3),(6,0),(6,4)],4,[3,6],[.copy 25 [0,1,4,6],.copy 45 [0,1,6,4,3],.ring 4 2 [4,6,0,2],.previous 0,.previous 0,.previous 64,.previous 0,.previous 66]⟩

private def row68 : SearchRow :=
  ⟨8,[(2,0),(3,2),(4,3),(5,3),(6,0),(7,4),(7,6)],7,[4,6],[.copy 67 [0,1,2,3,4,5,7],.copy 45 [0,1,6,7,4],.ring 7 2 [7,4,3,2],.copy 67 [0,1,2,3,7,4,6],.previous 0,.ring 7 5 [7,4,3,5],.previous 0,.previous 0]⟩

private def row69 : SearchRow :=
  ⟨8,[(2,0),(3,2),(4,3),(5,3),(6,0),(7,6)],7,[1,6],[.copy 25 [0,1,6,7],.previous 0,.ring 7 2 [7,6,0,2],.copy 67 [0,1,2,3,7,4,6],.previous 68,.copy 68 [0,1,2,3,5,4,6,7],.previous 0,.previous 0]⟩

private def row70 : SearchRow :=
  ⟨7,[(2,0),(3,2),(4,3),(5,3),(6,0)],6,[0,1],[.previous 0,.previous 0,.copy 25 [0,1,2,6],.ring 6 3 [6,0,2,3],.previous 67,.copy 67 [0,1,2,3,5,4,6],.previous 0,.previous 69]⟩

private def row71 : SearchRow :=
  ⟨6,[(2,0),(3,2),(4,3),(5,3)],0,[2],[.previous 0,.previous 60,.previous 0,.copy 25 [0,1,2,3],.ring 0 4 [0,2,3,4],.ring 0 5 [0,2,3,5],.previous 70]⟩

private def row72 : SearchRow :=
  ⟨5,[(2,0),(3,2),(4,3)],3,[2,4],[.copy 25 [0,1,2,3],.previous 45,.previous 0,.previous 0,.previous 0,.previous 71]⟩

private def row73 : SearchRow :=
  ⟨4,[(2,0),(3,2)],3,[1,2],[.previous 25,.previous 0,.previous 0,.previous 0,.previous 72]⟩

private def row74 : SearchRow :=
  ⟨3,[(2,0)],2,[0,1],[.previous 0,.previous 0,.previous 0,.previous 73]⟩

private def row75 : SearchRow :=
  ⟨2,[],0,[1],[.previous 0,.previous 0,.previous 74]⟩

private def db (i : ℕ) : SearchRow :=
  (if i < 38 then (if i < 19 then (if i < 9 then (if i < 4 then (if i < 2 then (if i < 1 then row0 else row1) else (if i < 3 then row2 else row3)) else (if i < 6 then (if i < 5 then row4 else row5) else (if i < 7 then row6 else (if i < 8 then row7 else row8)))) else (if i < 14 then (if i < 11 then (if i < 10 then row9 else row10) else (if i < 12 then row11 else (if i < 13 then row12 else row13))) else (if i < 16 then (if i < 15 then row14 else row15) else (if i < 17 then row16 else (if i < 18 then row17 else row18))))) else (if i < 28 then (if i < 23 then (if i < 21 then (if i < 20 then row19 else row20) else (if i < 22 then row21 else row22)) else (if i < 25 then (if i < 24 then row23 else row24) else (if i < 26 then row25 else (if i < 27 then row26 else row27)))) else (if i < 33 then (if i < 30 then (if i < 29 then row28 else row29) else (if i < 31 then row30 else (if i < 32 then row31 else row32))) else (if i < 35 then (if i < 34 then row33 else row34) else (if i < 36 then row35 else (if i < 37 then row36 else row37)))))) else (if i < 57 then (if i < 47 then (if i < 42 then (if i < 40 then (if i < 39 then row38 else row39) else (if i < 41 then row40 else row41)) else (if i < 44 then (if i < 43 then row42 else row43) else (if i < 45 then row44 else (if i < 46 then row45 else row46)))) else (if i < 52 then (if i < 49 then (if i < 48 then row47 else row48) else (if i < 50 then row49 else (if i < 51 then row50 else row51))) else (if i < 54 then (if i < 53 then row52 else row53) else (if i < 55 then row54 else (if i < 56 then row55 else row56))))) else (if i < 66 then (if i < 61 then (if i < 59 then (if i < 58 then row57 else row58) else (if i < 60 then row59 else row60)) else (if i < 63 then (if i < 62 then row61 else row62) else (if i < 64 then row63 else (if i < 65 then row64 else row65)))) else (if i < 71 then (if i < 68 then (if i < 67 then row66 else row67) else (if i < 69 then row68 else (if i < 70 then row69 else row70))) else (if i < 73 then (if i < 72 then row71 else row72) else (if i < 74 then row73 else (if i < 75 then row74 else row75)))))))

private theorem join {P : ℕ → Prop} {offset left right : ℕ}
    (a : ∀ j : Fin left, P (offset+j.val))
    (b : ∀ j : Fin right, P ((offset+left)+j.val)) :
    ∀ j : Fin (left+right), P (offset+j.val) := by
  intro j
  by_cases low : j.val < left
  · exact a ⟨j.val,low⟩
  · have inside : j.val-left < right := by have := j.isLt; omega
    have step := b ⟨j.val-left,inside⟩
    change P ((offset+left)+(j.val-left)) at step
    rwa [show (offset+left)+(j.val-left) = offset+j.val by omega] at step

private theorem block4 : ∀ j : Fin 4, rowValid db 8 (0+j.val) = true :=
  by decide +kernel

private theorem block6 : ∀ j : Fin 2, rowValid db 8 (4+j.val) = true :=
  by decide +kernel

private theorem block7 : ∀ j : Fin 3, rowValid db 8 (6+j.val) = true :=
  by decide +kernel

private theorem block5 : ∀ j : Fin 5, rowValid db 8 (4+j.val) = true :=
  join (P := fun i => rowValid db 8 i = true) (offset := 4) (left := 2) (right := 3) block6 block7

private theorem block3 : ∀ j : Fin 9, rowValid db 8 (0+j.val) = true :=
  join (P := fun i => rowValid db 8 i = true) (offset := 0) (left := 4) (right := 5) block4 block5

private theorem block10 : ∀ j : Fin 2, rowValid db 8 (9+j.val) = true :=
  by decide +kernel

private theorem block11 : ∀ j : Fin 3, rowValid db 8 (11+j.val) = true :=
  by decide +kernel

private theorem block9 : ∀ j : Fin 5, rowValid db 8 (9+j.val) = true :=
  join (P := fun i => rowValid db 8 i = true) (offset := 9) (left := 2) (right := 3) block10 block11

private theorem block13 : ∀ j : Fin 2, rowValid db 8 (14+j.val) = true :=
  by decide +kernel

private theorem block14 : ∀ j : Fin 3, rowValid db 8 (16+j.val) = true :=
  by decide +kernel

private theorem block12 : ∀ j : Fin 5, rowValid db 8 (14+j.val) = true :=
  join (P := fun i => rowValid db 8 i = true) (offset := 14) (left := 2) (right := 3) block13 block14

private theorem block8 : ∀ j : Fin 10, rowValid db 8 (9+j.val) = true :=
  join (P := fun i => rowValid db 8 i = true) (offset := 9) (left := 5) (right := 5) block9 block12

private theorem block2 : ∀ j : Fin 19, rowValid db 8 (0+j.val) = true :=
  join (P := fun i => rowValid db 8 i = true) (offset := 0) (left := 9) (right := 10) block3 block8

private theorem block17 : ∀ j : Fin 4, rowValid db 8 (19+j.val) = true :=
  by decide +kernel

private theorem block19 : ∀ j : Fin 2, rowValid db 8 (23+j.val) = true :=
  by decide +kernel

private theorem block20 : ∀ j : Fin 3, rowValid db 8 (25+j.val) = true :=
  by decide +kernel

private theorem block18 : ∀ j : Fin 5, rowValid db 8 (23+j.val) = true :=
  join (P := fun i => rowValid db 8 i = true) (offset := 23) (left := 2) (right := 3) block19 block20

private theorem block16 : ∀ j : Fin 9, rowValid db 8 (19+j.val) = true :=
  join (P := fun i => rowValid db 8 i = true) (offset := 19) (left := 4) (right := 5) block17 block18

private theorem block23 : ∀ j : Fin 2, rowValid db 8 (28+j.val) = true :=
  by decide +kernel

private theorem block24 : ∀ j : Fin 3, rowValid db 8 (30+j.val) = true :=
  by decide +kernel

private theorem block22 : ∀ j : Fin 5, rowValid db 8 (28+j.val) = true :=
  join (P := fun i => rowValid db 8 i = true) (offset := 28) (left := 2) (right := 3) block23 block24

private theorem block26 : ∀ j : Fin 2, rowValid db 8 (33+j.val) = true :=
  by decide +kernel

private theorem block27 : ∀ j : Fin 3, rowValid db 8 (35+j.val) = true :=
  by decide +kernel

private theorem block25 : ∀ j : Fin 5, rowValid db 8 (33+j.val) = true :=
  join (P := fun i => rowValid db 8 i = true) (offset := 33) (left := 2) (right := 3) block26 block27

private theorem block21 : ∀ j : Fin 10, rowValid db 8 (28+j.val) = true :=
  join (P := fun i => rowValid db 8 i = true) (offset := 28) (left := 5) (right := 5) block22 block25

private theorem block15 : ∀ j : Fin 19, rowValid db 8 (19+j.val) = true :=
  join (P := fun i => rowValid db 8 i = true) (offset := 19) (left := 9) (right := 10) block16 block21

private theorem block1 : ∀ j : Fin 38, rowValid db 8 (0+j.val) = true :=
  join (P := fun i => rowValid db 8 i = true) (offset := 0) (left := 19) (right := 19) block2 block15

private theorem block31 : ∀ j : Fin 4, rowValid db 8 (38+j.val) = true :=
  by decide +kernel

private theorem block33 : ∀ j : Fin 2, rowValid db 8 (42+j.val) = true :=
  by decide +kernel

private theorem block34 : ∀ j : Fin 3, rowValid db 8 (44+j.val) = true :=
  by decide +kernel

private theorem block32 : ∀ j : Fin 5, rowValid db 8 (42+j.val) = true :=
  join (P := fun i => rowValid db 8 i = true) (offset := 42) (left := 2) (right := 3) block33 block34

private theorem block30 : ∀ j : Fin 9, rowValid db 8 (38+j.val) = true :=
  join (P := fun i => rowValid db 8 i = true) (offset := 38) (left := 4) (right := 5) block31 block32

private theorem block37 : ∀ j : Fin 2, rowValid db 8 (47+j.val) = true :=
  by decide +kernel

private theorem block38 : ∀ j : Fin 3, rowValid db 8 (49+j.val) = true :=
  by decide +kernel

private theorem block36 : ∀ j : Fin 5, rowValid db 8 (47+j.val) = true :=
  join (P := fun i => rowValid db 8 i = true) (offset := 47) (left := 2) (right := 3) block37 block38

private theorem block40 : ∀ j : Fin 2, rowValid db 8 (52+j.val) = true :=
  by decide +kernel

private theorem block41 : ∀ j : Fin 3, rowValid db 8 (54+j.val) = true :=
  by decide +kernel

private theorem block39 : ∀ j : Fin 5, rowValid db 8 (52+j.val) = true :=
  join (P := fun i => rowValid db 8 i = true) (offset := 52) (left := 2) (right := 3) block40 block41

private theorem block35 : ∀ j : Fin 10, rowValid db 8 (47+j.val) = true :=
  join (P := fun i => rowValid db 8 i = true) (offset := 47) (left := 5) (right := 5) block36 block39

private theorem block29 : ∀ j : Fin 19, rowValid db 8 (38+j.val) = true :=
  join (P := fun i => rowValid db 8 i = true) (offset := 38) (left := 9) (right := 10) block30 block35

private theorem block44 : ∀ j : Fin 4, rowValid db 8 (57+j.val) = true :=
  by decide +kernel

private theorem block46 : ∀ j : Fin 2, rowValid db 8 (61+j.val) = true :=
  by decide +kernel

private theorem block47 : ∀ j : Fin 3, rowValid db 8 (63+j.val) = true :=
  by decide +kernel

private theorem block45 : ∀ j : Fin 5, rowValid db 8 (61+j.val) = true :=
  join (P := fun i => rowValid db 8 i = true) (offset := 61) (left := 2) (right := 3) block46 block47

private theorem block43 : ∀ j : Fin 9, rowValid db 8 (57+j.val) = true :=
  join (P := fun i => rowValid db 8 i = true) (offset := 57) (left := 4) (right := 5) block44 block45

private theorem block50 : ∀ j : Fin 2, rowValid db 8 (66+j.val) = true :=
  by decide +kernel

private theorem block51 : ∀ j : Fin 3, rowValid db 8 (68+j.val) = true :=
  by decide +kernel

private theorem block49 : ∀ j : Fin 5, rowValid db 8 (66+j.val) = true :=
  join (P := fun i => rowValid db 8 i = true) (offset := 66) (left := 2) (right := 3) block50 block51

private theorem block53 : ∀ j : Fin 2, rowValid db 8 (71+j.val) = true :=
  by decide +kernel

private theorem block54 : ∀ j : Fin 3, rowValid db 8 (73+j.val) = true :=
  by decide +kernel

private theorem block52 : ∀ j : Fin 5, rowValid db 8 (71+j.val) = true :=
  join (P := fun i => rowValid db 8 i = true) (offset := 71) (left := 2) (right := 3) block53 block54

private theorem block48 : ∀ j : Fin 10, rowValid db 8 (66+j.val) = true :=
  join (P := fun i => rowValid db 8 i = true) (offset := 66) (left := 5) (right := 5) block49 block52

private theorem block42 : ∀ j : Fin 19, rowValid db 8 (57+j.val) = true :=
  join (P := fun i => rowValid db 8 i = true) (offset := 57) (left := 9) (right := 10) block43 block48

private theorem block28 : ∀ j : Fin 38, rowValid db 8 (38+j.val) = true :=
  join (P := fun i => rowValid db 8 i = true) (offset := 38) (left := 19) (right := 19) block29 block42

private theorem block0 : ∀ j : Fin 76, rowValid db 8 (0+j.val) = true :=
  join (P := fun i => rowValid db 8 i = true) (offset := 0) (left := 38) (right := 38) block1 block28

private theorem verified (i : Fin 76) : rowValid db 8 i = true := by
  simpa using block0 i

theorem complete {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset V) (many : 3 ≤ Fintype.card V)
    (cap : Fintype.card V ≤ 8) (few : M.card ≤ 2) (floor : ∀ x, 2 ≤ G.degree x)
    (ordinary : ∀ x ∉ M, 3 ≤ G.degree x) : Dyadic G :=
  conclude G M many cap few floor ordinary db 76 75 (by decide) rfl rfl verified

end W402.Bound8
