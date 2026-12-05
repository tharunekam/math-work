module
prelude
public import SquareRange00
public import SquareRange01
public import SquareRange02
public import SquareRange03
public import SquareRange04
public import SquareRange05
public import SquareRange06
public import SquareRange07
public import SquareRange08
public import SquareRange09
public import SquareRange10
public import SquareRange11
public import SquareRange12
public import SquareRange13
public import SquareRange14
public import SquareRange15
public import SquareRange16
public import SquareRange17
public import SquareRange18
public import SquareRange19
public import SquareRange20
public import SquareRange21
public import SquareRange22
public import SquareRange23
public import SquareRange24
public import SquareRange25
public import SquareRange26
public import SquareRange27
public import SquareRange28
public import SquareRange29
public import SquareRange30
import Init.Omega
import Init.ByCases
@[expose] public section
namespace A154258.SquareProgression
theorem covered_below966 {m : Nat} (pos : 0<m) (small : m<966) :
    coverCheck primes m = true := by
  by_cases b0 : m < 33
  · have he : (m-1)+1=m := by omega
    simpa only [he] using covers00 ⟨m-1,by omega⟩
  by_cases b1 : m < 65
  · have he : (m-33)+33=m := by omega
    simpa only [he] using covers01 ⟨m-33,by omega⟩
  by_cases b2 : m < 97
  · have he : (m-65)+65=m := by omega
    simpa only [he] using covers02 ⟨m-65,by omega⟩
  by_cases b3 : m < 129
  · have he : (m-97)+97=m := by omega
    simpa only [he] using covers03 ⟨m-97,by omega⟩
  by_cases b4 : m < 161
  · have he : (m-129)+129=m := by omega
    simpa only [he] using covers04 ⟨m-129,by omega⟩
  by_cases b5 : m < 193
  · have he : (m-161)+161=m := by omega
    simpa only [he] using covers05 ⟨m-161,by omega⟩
  by_cases b6 : m < 225
  · have he : (m-193)+193=m := by omega
    simpa only [he] using covers06 ⟨m-193,by omega⟩
  by_cases b7 : m < 257
  · have he : (m-225)+225=m := by omega
    simpa only [he] using covers07 ⟨m-225,by omega⟩
  by_cases b8 : m < 289
  · have he : (m-257)+257=m := by omega
    simpa only [he] using covers08 ⟨m-257,by omega⟩
  by_cases b9 : m < 321
  · have he : (m-289)+289=m := by omega
    simpa only [he] using covers09 ⟨m-289,by omega⟩
  by_cases b10 : m < 353
  · have he : (m-321)+321=m := by omega
    simpa only [he] using covers10 ⟨m-321,by omega⟩
  by_cases b11 : m < 385
  · have he : (m-353)+353=m := by omega
    simpa only [he] using covers11 ⟨m-353,by omega⟩
  by_cases b12 : m < 417
  · have he : (m-385)+385=m := by omega
    simpa only [he] using covers12 ⟨m-385,by omega⟩
  by_cases b13 : m < 449
  · have he : (m-417)+417=m := by omega
    simpa only [he] using covers13 ⟨m-417,by omega⟩
  by_cases b14 : m < 481
  · have he : (m-449)+449=m := by omega
    simpa only [he] using covers14 ⟨m-449,by omega⟩
  by_cases b15 : m < 513
  · have he : (m-481)+481=m := by omega
    simpa only [he] using covers15 ⟨m-481,by omega⟩
  by_cases b16 : m < 545
  · have he : (m-513)+513=m := by omega
    simpa only [he] using covers16 ⟨m-513,by omega⟩
  by_cases b17 : m < 577
  · have he : (m-545)+545=m := by omega
    simpa only [he] using covers17 ⟨m-545,by omega⟩
  by_cases b18 : m < 609
  · have he : (m-577)+577=m := by omega
    simpa only [he] using covers18 ⟨m-577,by omega⟩
  by_cases b19 : m < 641
  · have he : (m-609)+609=m := by omega
    simpa only [he] using covers19 ⟨m-609,by omega⟩
  by_cases b20 : m < 673
  · have he : (m-641)+641=m := by omega
    simpa only [he] using covers20 ⟨m-641,by omega⟩
  by_cases b21 : m < 705
  · have he : (m-673)+673=m := by omega
    simpa only [he] using covers21 ⟨m-673,by omega⟩
  by_cases b22 : m < 737
  · have he : (m-705)+705=m := by omega
    simpa only [he] using covers22 ⟨m-705,by omega⟩
  by_cases b23 : m < 769
  · have he : (m-737)+737=m := by omega
    simpa only [he] using covers23 ⟨m-737,by omega⟩
  by_cases b24 : m < 801
  · have he : (m-769)+769=m := by omega
    simpa only [he] using covers24 ⟨m-769,by omega⟩
  by_cases b25 : m < 833
  · have he : (m-801)+801=m := by omega
    simpa only [he] using covers25 ⟨m-801,by omega⟩
  by_cases b26 : m < 865
  · have he : (m-833)+833=m := by omega
    simpa only [he] using covers26 ⟨m-833,by omega⟩
  by_cases b27 : m < 897
  · have he : (m-865)+865=m := by omega
    simpa only [he] using covers27 ⟨m-865,by omega⟩
  by_cases b28 : m < 929
  · have he : (m-897)+897=m := by omega
    simpa only [he] using covers28 ⟨m-897,by omega⟩
  by_cases b29 : m < 961
  · have he : (m-929)+929=m := by omega
    simpa only [he] using covers29 ⟨m-929,by omega⟩
  by_cases b30 : m < 966
  · have he : (m-961)+961=m := by omega
    simpa only [he] using covers30 ⟨m-961,by omega⟩
  omega
end A154258.SquareProgression
#print axioms A154258.SquareProgression.covered_below966
