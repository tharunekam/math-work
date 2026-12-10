import CopyCore
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace E107Copy91

private def packet208 : List String := ["Ug,BJE/_.3'AQ3{+R<h1W[4$RF^LW$h+","{?yJf`x+z1=4]I9jK?rZeBUe8@E1p+PR",",EOpIQq0hpZP|217nx[F`$m2DTcAxi#T","8S$#y1p@]_0@.^2<ySK)*-S1m4,06kFW","h1eEH*Y'{PX*=zl#ZwBi6?|b.^UH^mn:","+=k;^DNhpQwbWpJA061|u|Asy%WV[$&_","N1D/yr4$-NE?$'#<Q't3AipjT``hW9$O","xfpp|:('6%6O}D-tKG9;Ed%/](_HG2AW","vff'E:|9u7H]Ww:YbZ38tkAju8^@v8$h","i0v|WP=S`b>FU5LG{Z;=9dY<H=b/tx)n","-0)pii$On#"]

theorem fallback208 : Refuted 208 :=
  certified 208 [3,213,394,550,683,792,882,955,1011,1053,1082,1102,1115,1121] packet208 (by decide +kernel) (by decide +kernel)
#print axioms fallback208
end E107Copy91
