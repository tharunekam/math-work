import Core5608SupportPage00
import Core5608SupportPage01
import Core5608SupportPage02
import Core5608SupportPage03
import Core5608SupportPage04
import Core5608SupportPage05
import Core5608SupportPage06
import Core5608SupportPage07
import Core5608SupportPage08
import Core5608SupportPage09
import Core5608SupportPage10
import Core5608SupportPage11
import Core5608SupportPage12
import Core5608SupportPage13
import Core5608SupportPage14
import Core5608SupportPage15
import Core5608SupportPage16
import Core5608SupportPage17
import Core5608SupportPage18
import Core5608SupportPage19
import Core5608SupportPage20
import Core5608SupportPage21
import Core5608SupportPage22
import Core5608SupportPage23
import Core5608SupportPage24
import Core5608SupportPage25
import Core5608SupportPage26
import Core5608SupportPage27
import Core5608SupportPage28
import Core5608SupportPage29
import Core5608SupportPage30
import Core5608SupportPage31
import Core5608SupportPage32
import Core5608SupportPage33
import Core5608SupportPage34
import Core5608SupportPage35
import Core5608SupportPage36
import Core5608SupportPage37
import Core5608SupportPage38
import Core5608SupportPage39
import Core5608SupportPage40
import Core5608SupportPage41
import Core5608SupportPage42
import Core5608SupportPage43
import Core5608SupportPage44
import Core5608SupportPage45
import Core5608SupportPage46
import Core5608SupportPage47
import Core5608SupportPage48
import Core5608SupportPage49
import Core5608SupportPage50
import Core5608SupportPage51

namespace Erdos132.Core5608CatalogueSupport

open Erdos132.PatternRestriction Erdos132.FiveSpokeEncoding
open Erdos132.SixCatalogueSupport Erdos132.SixObserverCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 150000

def certificate (index : Fin 831) (omitted : Fin 6)
    (a : Fin 6) (b : Fin 5) (c : Fin 4) (d : Fin 3) (e : Fin 2) : Nat :=
  if h : index.val < 16 then Erdos132.Core5608CatalogueSupport.Page00.certificate ⟨index.val - 0, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 32 then Erdos132.Core5608CatalogueSupport.Page01.certificate ⟨index.val - 16, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 48 then Erdos132.Core5608CatalogueSupport.Page02.certificate ⟨index.val - 32, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 64 then Erdos132.Core5608CatalogueSupport.Page03.certificate ⟨index.val - 48, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 80 then Erdos132.Core5608CatalogueSupport.Page04.certificate ⟨index.val - 64, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 96 then Erdos132.Core5608CatalogueSupport.Page05.certificate ⟨index.val - 80, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 112 then Erdos132.Core5608CatalogueSupport.Page06.certificate ⟨index.val - 96, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 128 then Erdos132.Core5608CatalogueSupport.Page07.certificate ⟨index.val - 112, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 144 then Erdos132.Core5608CatalogueSupport.Page08.certificate ⟨index.val - 128, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 160 then Erdos132.Core5608CatalogueSupport.Page09.certificate ⟨index.val - 144, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 176 then Erdos132.Core5608CatalogueSupport.Page10.certificate ⟨index.val - 160, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 192 then Erdos132.Core5608CatalogueSupport.Page11.certificate ⟨index.val - 176, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 208 then Erdos132.Core5608CatalogueSupport.Page12.certificate ⟨index.val - 192, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 224 then Erdos132.Core5608CatalogueSupport.Page13.certificate ⟨index.val - 208, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 240 then Erdos132.Core5608CatalogueSupport.Page14.certificate ⟨index.val - 224, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 256 then Erdos132.Core5608CatalogueSupport.Page15.certificate ⟨index.val - 240, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 272 then Erdos132.Core5608CatalogueSupport.Page16.certificate ⟨index.val - 256, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 288 then Erdos132.Core5608CatalogueSupport.Page17.certificate ⟨index.val - 272, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 304 then Erdos132.Core5608CatalogueSupport.Page18.certificate ⟨index.val - 288, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 320 then Erdos132.Core5608CatalogueSupport.Page19.certificate ⟨index.val - 304, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 336 then Erdos132.Core5608CatalogueSupport.Page20.certificate ⟨index.val - 320, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 352 then Erdos132.Core5608CatalogueSupport.Page21.certificate ⟨index.val - 336, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 368 then Erdos132.Core5608CatalogueSupport.Page22.certificate ⟨index.val - 352, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 384 then Erdos132.Core5608CatalogueSupport.Page23.certificate ⟨index.val - 368, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 400 then Erdos132.Core5608CatalogueSupport.Page24.certificate ⟨index.val - 384, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 416 then Erdos132.Core5608CatalogueSupport.Page25.certificate ⟨index.val - 400, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 432 then Erdos132.Core5608CatalogueSupport.Page26.certificate ⟨index.val - 416, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 448 then Erdos132.Core5608CatalogueSupport.Page27.certificate ⟨index.val - 432, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 464 then Erdos132.Core5608CatalogueSupport.Page28.certificate ⟨index.val - 448, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 480 then Erdos132.Core5608CatalogueSupport.Page29.certificate ⟨index.val - 464, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 496 then Erdos132.Core5608CatalogueSupport.Page30.certificate ⟨index.val - 480, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 512 then Erdos132.Core5608CatalogueSupport.Page31.certificate ⟨index.val - 496, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 528 then Erdos132.Core5608CatalogueSupport.Page32.certificate ⟨index.val - 512, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 544 then Erdos132.Core5608CatalogueSupport.Page33.certificate ⟨index.val - 528, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 560 then Erdos132.Core5608CatalogueSupport.Page34.certificate ⟨index.val - 544, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 576 then Erdos132.Core5608CatalogueSupport.Page35.certificate ⟨index.val - 560, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 592 then Erdos132.Core5608CatalogueSupport.Page36.certificate ⟨index.val - 576, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 608 then Erdos132.Core5608CatalogueSupport.Page37.certificate ⟨index.val - 592, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 624 then Erdos132.Core5608CatalogueSupport.Page38.certificate ⟨index.val - 608, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 640 then Erdos132.Core5608CatalogueSupport.Page39.certificate ⟨index.val - 624, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 656 then Erdos132.Core5608CatalogueSupport.Page40.certificate ⟨index.val - 640, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 672 then Erdos132.Core5608CatalogueSupport.Page41.certificate ⟨index.val - 656, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 688 then Erdos132.Core5608CatalogueSupport.Page42.certificate ⟨index.val - 672, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 704 then Erdos132.Core5608CatalogueSupport.Page43.certificate ⟨index.val - 688, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 720 then Erdos132.Core5608CatalogueSupport.Page44.certificate ⟨index.val - 704, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 736 then Erdos132.Core5608CatalogueSupport.Page45.certificate ⟨index.val - 720, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 752 then Erdos132.Core5608CatalogueSupport.Page46.certificate ⟨index.val - 736, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 768 then Erdos132.Core5608CatalogueSupport.Page47.certificate ⟨index.val - 752, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 784 then Erdos132.Core5608CatalogueSupport.Page48.certificate ⟨index.val - 768, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 800 then Erdos132.Core5608CatalogueSupport.Page49.certificate ⟨index.val - 784, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else if h : index.val < 816 then Erdos132.Core5608CatalogueSupport.Page50.certificate ⟨index.val - 800, by
      have bound := index.isLt
      omega⟩ omitted a b c d e
  else Erdos132.Core5608CatalogueSupport.Page51.certificate ⟨index.val - 816, by
      have bound := index.isLt
      omega⟩ omitted a b c d e

theorem checked : ∀ index omitted a b c d e,
    Check (frame omitted) (Erdos132.Core5608Support.mask omitted)
      (model index) (permutation a b c d e) (certificate index omitted a b c d e) := by
  intro index omitted a b c d e
  fin_cases index
  · exact Erdos132.Core5608CatalogueSupport.Page00.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page00.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page00.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page00.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page00.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page00.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page00.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page00.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page00.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page00.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page00.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page00.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page00.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page00.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page00.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page00.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page01.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page01.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page01.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page01.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page01.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page01.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page01.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page01.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page01.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page01.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page01.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page01.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page01.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page01.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page01.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page01.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page02.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page02.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page02.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page02.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page02.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page02.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page02.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page02.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page02.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page02.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page02.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page02.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page02.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page02.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page02.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page02.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page03.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page03.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page03.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page03.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page03.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page03.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page03.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page03.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page03.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page03.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page03.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page03.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page03.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page03.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page03.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page03.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page04.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page04.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page04.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page04.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page04.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page04.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page04.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page04.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page04.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page04.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page04.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page04.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page04.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page04.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page04.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page04.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page05.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page05.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page05.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page05.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page05.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page05.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page05.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page05.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page05.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page05.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page05.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page05.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page05.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page05.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page05.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page05.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page06.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page06.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page06.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page06.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page06.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page06.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page06.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page06.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page06.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page06.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page06.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page06.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page06.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page06.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page06.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page06.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page07.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page07.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page07.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page07.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page07.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page07.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page07.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page07.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page07.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page07.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page07.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page07.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page07.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page07.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page07.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page07.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page08.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page08.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page08.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page08.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page08.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page08.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page08.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page08.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page08.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page08.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page08.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page08.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page08.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page08.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page08.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page08.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page09.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page09.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page09.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page09.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page09.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page09.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page09.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page09.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page09.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page09.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page09.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page09.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page09.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page09.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page09.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page09.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page10.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page10.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page10.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page10.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page10.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page10.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page10.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page10.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page10.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page10.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page10.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page10.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page10.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page10.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page10.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page10.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page11.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page11.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page11.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page11.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page11.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page11.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page11.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page11.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page11.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page11.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page11.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page11.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page11.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page11.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page11.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page11.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page12.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page12.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page12.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page12.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page12.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page12.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page12.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page12.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page12.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page12.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page12.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page12.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page12.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page12.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page12.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page12.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page13.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page13.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page13.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page13.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page13.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page13.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page13.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page13.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page13.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page13.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page13.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page13.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page13.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page13.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page13.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page13.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page14.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page14.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page14.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page14.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page14.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page14.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page14.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page14.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page14.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page14.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page14.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page14.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page14.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page14.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page14.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page14.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page15.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page15.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page15.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page15.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page15.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page15.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page15.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page15.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page15.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page15.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page15.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page15.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page15.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page15.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page15.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page15.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page16.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page16.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page16.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page16.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page16.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page16.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page16.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page16.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page16.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page16.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page16.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page16.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page16.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page16.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page16.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page16.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page17.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page17.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page17.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page17.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page17.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page17.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page17.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page17.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page17.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page17.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page17.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page17.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page17.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page17.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page17.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page17.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page18.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page18.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page18.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page18.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page18.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page18.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page18.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page18.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page18.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page18.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page18.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page18.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page18.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page18.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page18.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page18.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page19.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page19.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page19.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page19.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page19.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page19.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page19.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page19.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page19.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page19.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page19.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page19.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page19.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page19.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page19.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page19.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page20.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page20.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page20.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page20.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page20.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page20.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page20.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page20.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page20.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page20.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page20.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page20.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page20.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page20.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page20.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page20.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page21.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page21.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page21.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page21.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page21.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page21.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page21.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page21.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page21.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page21.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page21.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page21.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page21.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page21.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page21.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page21.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page22.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page22.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page22.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page22.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page22.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page22.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page22.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page22.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page22.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page22.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page22.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page22.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page22.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page22.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page22.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page22.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page23.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page23.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page23.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page23.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page23.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page23.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page23.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page23.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page23.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page23.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page23.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page23.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page23.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page23.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page23.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page23.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page24.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page24.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page24.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page24.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page24.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page24.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page24.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page24.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page24.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page24.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page24.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page24.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page24.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page24.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page24.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page24.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page25.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page25.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page25.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page25.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page25.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page25.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page25.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page25.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page25.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page25.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page25.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page25.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page25.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page25.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page25.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page25.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page26.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page26.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page26.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page26.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page26.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page26.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page26.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page26.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page26.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page26.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page26.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page26.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page26.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page26.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page26.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page26.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page27.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page27.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page27.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page27.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page27.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page27.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page27.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page27.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page27.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page27.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page27.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page27.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page27.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page27.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page27.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page27.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page28.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page28.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page28.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page28.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page28.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page28.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page28.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page28.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page28.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page28.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page28.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page28.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page28.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page28.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page28.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page28.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page29.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page29.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page29.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page29.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page29.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page29.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page29.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page29.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page29.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page29.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page29.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page29.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page29.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page29.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page29.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page29.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page30.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page30.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page30.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page30.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page30.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page30.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page30.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page30.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page30.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page30.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page30.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page30.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page30.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page30.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page30.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page30.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page31.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page31.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page31.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page31.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page31.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page31.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page31.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page31.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page31.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page31.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page31.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page31.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page31.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page31.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page31.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page31.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page32.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page32.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page32.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page32.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page32.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page32.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page32.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page32.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page32.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page32.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page32.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page32.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page32.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page32.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page32.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page32.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page33.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page33.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page33.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page33.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page33.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page33.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page33.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page33.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page33.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page33.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page33.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page33.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page33.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page33.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page33.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page33.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page34.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page34.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page34.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page34.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page34.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page34.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page34.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page34.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page34.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page34.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page34.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page34.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page34.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page34.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page34.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page34.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page35.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page35.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page35.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page35.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page35.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page35.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page35.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page35.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page35.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page35.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page35.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page35.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page35.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page35.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page35.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page35.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page36.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page36.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page36.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page36.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page36.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page36.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page36.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page36.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page36.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page36.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page36.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page36.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page36.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page36.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page36.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page36.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page37.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page37.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page37.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page37.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page37.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page37.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page37.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page37.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page37.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page37.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page37.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page37.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page37.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page37.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page37.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page37.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page38.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page38.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page38.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page38.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page38.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page38.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page38.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page38.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page38.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page38.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page38.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page38.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page38.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page38.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page38.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page38.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page39.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page39.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page39.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page39.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page39.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page39.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page39.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page39.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page39.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page39.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page39.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page39.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page39.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page39.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page39.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page39.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page40.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page40.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page40.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page40.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page40.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page40.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page40.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page40.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page40.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page40.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page40.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page40.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page40.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page40.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page40.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page40.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page41.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page41.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page41.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page41.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page41.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page41.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page41.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page41.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page41.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page41.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page41.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page41.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page41.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page41.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page41.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page41.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page42.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page42.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page42.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page42.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page42.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page42.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page42.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page42.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page42.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page42.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page42.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page42.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page42.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page42.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page42.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page42.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page43.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page43.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page43.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page43.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page43.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page43.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page43.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page43.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page43.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page43.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page43.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page43.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page43.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page43.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page43.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page43.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page44.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page44.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page44.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page44.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page44.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page44.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page44.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page44.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page44.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page44.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page44.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page44.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page44.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page44.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page44.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page44.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page45.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page45.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page45.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page45.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page45.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page45.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page45.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page45.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page45.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page45.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page45.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page45.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page45.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page45.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page45.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page45.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page46.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page46.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page46.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page46.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page46.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page46.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page46.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page46.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page46.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page46.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page46.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page46.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page46.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page46.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page46.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page46.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page47.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page47.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page47.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page47.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page47.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page47.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page47.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page47.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page47.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page47.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page47.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page47.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page47.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page47.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page47.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page47.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page48.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page48.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page48.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page48.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page48.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page48.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page48.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page48.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page48.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page48.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page48.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page48.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page48.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page48.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page48.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page48.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page49.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page49.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page49.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page49.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page49.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page49.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page49.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page49.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page49.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page49.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page49.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page49.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page49.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page49.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page49.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page49.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page50.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page50.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page50.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page50.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page50.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page50.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page50.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page50.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page50.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page50.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page50.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page50.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page50.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page50.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page50.checked 14 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page50.checked 15 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page51.checked 0 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page51.checked 1 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page51.checked 2 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page51.checked 3 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page51.checked 4 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page51.checked 5 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page51.checked 6 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page51.checked 7 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page51.checked 8 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page51.checked 9 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page51.checked 10 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page51.checked 11 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page51.checked 12 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page51.checked 13 omitted a b c d e
  · exact Erdos132.Core5608CatalogueSupport.Page51.checked 14 omitted a b c d e

theorem model_admitted (omitted : Fin 6) (index : Fin 831) (target : Colouring 6 7)
    (embedding : Embedding (model index) target)
    (old : ∀ edge, label target (edgeLeft edge).castSucc (edgeRight edge).castSucc =
      frame omitted edge) :
    (Erdos132.Core5608Support.mask omitted).testBit
      (encode (fun i => label target i.castSucc 5)).val = true :=
  admits_embedding (frame omitted) (Erdos132.Core5608Support.mask omitted)
    (model index) target (certificate index omitted) (checked index omitted) embedding old

theorem classified_admitted (omitted : Fin 6) (target : Colouring 6 7)
    (classified : Classified target)
    (old : ∀ edge, label target (edgeLeft edge).castSucc (edgeRight edge).castSucc =
      frame omitted edge) :
    (Erdos132.Core5608Support.mask omitted).testBit
      (encode (fun i => label target i.castSucc 5)).val = true := by
  obtain ⟨index, ⟨embedding⟩⟩ := classified
  exact model_admitted omitted index target embedding old

def LocallyCovered (actual : Fin 6 → Fin 7) : Prop :=
  ∀ omitted : Fin 6,
    UsesAll (frame omitted) (fun i => actual (Erdos132.Core5608Support.positions omitted i)) ∨
      Classified (localPattern omitted actual)

theorem supported (actual : Fin 6 → Fin 7) (covered : LocallyCovered actual) :
    ∀ omitted, (Erdos132.Core5608Support.table omitted).Valid actual := by
  intro omitted
  change (fun position => actual (Erdos132.Core5608Support.positions omitted position)) ∈
    Finset.univ.filter (fun row : Fin 5 → Fin 7 =>
      (Erdos132.Core5608Support.mask omitted).testBit (encode row).val = true)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rcases covered omitted with full | classified
  · exact full_admitted omitted _ full
  · have result := classified_admitted omitted (localPattern omitted actual) classified
      (old_edges omitted actual)
    simpa only [observer_edges omitted actual] using result

end Erdos132.Core5608CatalogueSupport

#print axioms Erdos132.Core5608CatalogueSupport.checked
#print axioms Erdos132.Core5608CatalogueSupport.model_admitted
#print axioms Erdos132.Core5608CatalogueSupport.classified_admitted
#print axioms Erdos132.Core5608CatalogueSupport.supported
