# The entire 144-displacement fiber

Write S={F_i+F_j² : i,j≥2 with at least one odd Fibonacci value}. For all positive integers h, h and h−144 both belong to S if and only if h belongs to one of the following four sets or equals 530 or 619:

* 233+F_j² (j≥2), with alternate coordinates (11,j);
* 377+F_j² (j≥2), with alternate coordinates (13,j);
* F_i+169 (i≥2), with alternate coordinates (i,5);
* 144+F_j² (j≥4 and F_j odd), with alternate coordinates (2j−2,j−2).

Indeed F_13−F_11=F_14−F_13=F_7²−F_5²=144. The fourth line uses F_j²=F_(2j−2)+F_(j−2)². Since F_j is odd, the two right-side terms have opposite parity. The individual exceptions are 530=F_11+F_8²=144+F_14+F_4² and 619=F_15+F_4²=144+F_9+F_8².

For completeness take a labelled representation of the difference 144. If its four terms have no vanishing subsum, 079fe63b13db134f460205bf0e910b403a0fe63e bounds each term by 27,444,067·144. A same-type cancelling pair yields one of the three first lines, because 144 has exactly the two ordinary and one squared difference representations displayed. The monotone minimum-gap test exhausts these possibilities. A mixed cancelling pair has both values equal to 1 as shown in the same reference. The other two terms obey its two-term bound, hence are within the stated height. A cancelling triple can leave only a positive term of size 144. This must be F_12 since 144 is not a Fibonacci square. The remaining identity is F_j²=F_s+F_t². The all-index square-gap classification has the family s=2j−2,t=j−2 at j≥4, and precisely the extra triples (s,j,t)=(4,3,2),(5,4,3). The former has ineligible original parity and the latter is already on line four. The residual finite enumeration lists eligible shifts with both terms below the explicit bound, intersects with the 144-translate, and tests membership of all four full lines up to twice the height. This gives exactly the two listed exceptional values.

Thus the common genuine prime p=m²+144 now has *complete* original-input coverage for every one of the 6,917 certified prime roots ≤10^6. It covers exactly 422,034 distinct original inputs, across the disjoint root shells: 357,984 from the old three lines, 50,248 additional inputs on the fourth line, and 13,802 additional occurrences of the two isolated values. At m=999,763 one prime covers exactly 66 distinct original inputs. The same four-line coverage and the two fixed offsets hold for every m in the quadratic four-almost-prime sieve family. This theorem counts what this fixed p can supply; the unrestricted conjecture remains open.
