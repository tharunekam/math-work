"""Independent denominator-cleared certificate for the 27-label counting bound."""

from fractions import Fraction as F
from itertools import product
from math import comb, lcm


def main():
    y = list(map(F, [
        0, "2655/14", "1/2", 1, "16/7", "75/28", "75/28",
        "75/28", "81/28", "75/28", "75/28", "837/308", "75/28",
        "75/28", "39/14", 3, "1557/448", "24/7", "51/14",
        "729/133", "111/28", "111/28", "1209/308", "111/28",
        "111/28", "15/4", "8985/728",
    ]))
    # Coefficients of k, 1, r+s for the m2 and m3 terms, followed by
    # coefficients of k and 1 for m4 and the six-singletons coefficient.
    coeff = list(map(F, ["3/7","-3/7","-1/14",1,"-30/7","-1/28",
                         1,"-75/14","9/14"]))
    assert coeff[3] == F(5,7)+F(2,7)
    assert coeff[4] == -F(5,7)*(3+F(22,10))-F(2,7)*2
    assert coeff[7] == -4-F(21,15)-F(9,14)*F(6,15)+F(3,10)
    vertex = F(4545,14)
    scale = lcm(4, *(v.denominator for v in [*y,*coeff,vertex]))
    def scaled(v):
        result=scale*v
        assert result.denominator==1
        return result.numerator
    y=list(map(scaled,y))
    a,b,c,d,e,f,g,h,i=map(scaled,coeff)
    records=ties=0
    minimum=None
    for m1,m2,m3,m4 in product(range(7),range(4),range(4),range(4)):
        k=m1+2*m2+3*m3+4*m4
        if m1+m2+m3+m4>3 and (m2 or m3 or m4): continue
        if m4 and k>6: continue
        for left in range(1,27):
            for right in range(left,27):
                if k>left-1 or k>right-1 or (left-1)+(right-1)-k>25:
                    continue
                degrees=left+right
                correction=(m2*(a*k+b+c*degrees)+m3*(d*k+e+f*degrees)
                            +m4*(g*k+h)+i*(m1==6))
                slack=y[left]+y[right]+correction-k*scale
                assert slack>=0
                records+=1
                ties+=slack==0
                if slack>0 and (minimum is None or slack<minimum):
                    minimum=slack
    vertex_zero=0
    for red in range(27):
        blue=26-red
        quota=max(red,blue)//5
        slack=(scaled(vertex)-red*y[red]-blue*y[blue]
               -3*quota*scale//4-3*red*blue*scale//2)
        assert slack>=0
        vertex_zero+=slack==0
    upper=27*vertex
    required=3*comb(27,3)
    assert required-upper==F(135,14)
    print("edge records, tight",records,ties)
    print("least positive edge slack",F(minimum,scale))
    print("ordered color-degree pairs, tight",27,vertex_zero)
    print("upper, required, gap",upper,required,required-upper)


if __name__ == "__main__":
    main()
