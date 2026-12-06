import FrontSignature00
import FrontSignature01
import FrontSignature02
import FrontSignature03
import FrontSignature04
import FrontSignature05
import FrontSignature06
import FrontSignature07
import FrontSignature08
import FrontSignature09
import FrontSignature10
import FrontSignature11
import FrontSignature12
import FrontSignature13
import FrontSignature14
import FrontSignature15
import FrontSignature16
import FrontSignature17
import FrontSignature18
import FrontSignature19
import FrontSignature20
import FrontSignature21
import FrontSignature22
import FrontSignature23
import FrontSignature24
import FrontSignature25
import FrontSignature26
import FrontSignature27
import FrontSignature28
import FrontSignature29
import FrontSignature30
import FrontSignature31
import FrontSignature32
import FrontSignature33
import FrontSignature34
import FrontSignature35
import FrontSignatureJoin

/-! Exact incidence data for all 561 first-nine profiles and their reversals. -/
namespace Green17FrontSignatures

def entries : List Entry := entries0 ++ entries1 ++ entries2 ++ entries3 ++ entries4 ++ entries5 ++ entries6 ++ entries7 ++ entries8 ++ entries9 ++ entries10 ++ entries11 ++ entries12 ++ entries13 ++ entries14 ++ entries15 ++ entries16 ++ entries17 ++ entries18 ++ entries19 ++ entries20 ++ entries21 ++ entries22 ++ entries23 ++ entries24 ++ entries25 ++ entries26 ++ entries27 ++ entries28 ++ entries29 ++ entries30 ++ entries31 ++ entries32 ++ entries33 ++ entries34 ++ entries35

theorem all_valid : entries.all (fun x=>decide (Valid x))=true := by
  simp only [entries,List.all_append,data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12,data13,data14,data15,data16,data17,data18,data19,data20,data21,data22,data23,data24,data25,data26,data27,data28,data29,data30,data31,data32,data33,data34,data35,Bool.true_and]

theorem original_lower (cls : Classifies entries) (f : Nat → Bool) (m : Green17Embed12.Coloring f)
    (endEven : f 276=false) (endOdd : f 277=false)
    (even : 12≤Green17Embed12.Catalogue.population (Green17Embed12.Catalogue.half f 0) 139)
    (odd : 12≤Green17Embed12.Catalogue.population (Green17Embed12.Catalogue.half f 1) 139) :
    25≤Green17Embed12.Catalogue.population f 278 :=
  lower25 (fun x hx=>of_decide_eq_true (List.all_eq_true.mp all_valid x hx)) cls f m endEven endOdd even odd

#print axioms all_valid
#print axioms original_lower
end Green17FrontSignatures
