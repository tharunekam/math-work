"""Direct integer verification using four component multiplicities on 26 labels."""

from fractions import Fraction as F
from itertools import product
from math import comb, lcm


def main():
    y = list(map(F, [
        0,0,"1/2",1,"57149/28512","82691/28512","93383/28512","105857/28512",
        "57235/12672","48325/14256","43573/15840","223/88","241/96","21/8",
        "45/16",3,"51/16","27/8","57/16","15/4","371/96","169/44",
        "57407/15840","24661/7920","70561/28512","156301/13200",
    ]))
    vertex=F(237389,792)
    packing=F(235,792)
    singleton=F(47,48)
    # Affine components parameterized by (k, r+s, 1).
    coeff=[
        (F(3,8),-F(3,8)/6,-F(3,8)),
        (F(5,24)+F(5,12),-F(5,12)/8,-F(5,24)*(3+F(21,10))-2*F(5,12)),
        (F(17,66)+F(49,66),-F(49,66)/10+singleton/10,
         -F(17,66)*(4+F(20,15))-3*F(49,66)+packing-F(35,15)*singleton),
    ]
    scale=lcm(2, *(q.denominator for q in [vertex,*y,singleton,F(5,2)*packing,
                                           *(x for row in coeff for x in row)]))
    def integer(q):
        t=scale*q
        assert t.denominator==1
        return t.numerator
    y=list(map(integer,y))
    coeff=[list(map(integer,row)) for row in coeff]
    records=ties=0
    least=None
    for m1,m2,m3,m4 in product(range(7),range(4),range(4),range(4)):
        k=m1+2*m2+3*m3+4*m4
        if m1+m2+m3+m4>3 and (m2 or m3 or m4): continue
        if m4 and k>6: continue
        for left in range(1,26):
            for right in range(left,26):
                if k>left-1 or k>right-1 or (left-1)+(right-1)-k>24:
                    continue
                degrees=left+right
                correction=integer(singleton)*(m1==6)
                for m,(a,b,c) in zip([m2,m3,m4],coeff):
                    correction+=m*(a*k+b*degrees+c)
                slack=y[left]+y[right]+correction-k*scale
                assert slack>=0
                records+=1
                ties+=slack==0
                if slack>0 and (least is None or slack<least):
                    least=slack
    vertex_zero=0
    for red in range(26):
        blue=25-red
        slack=(integer(vertex)-red*y[red]-blue*y[blue]-3*red*blue*scale//2
               -integer(F(5,2)*packing)*(max(red,blue)//5))
        assert slack>=0
        vertex_zero+=slack==0
    upper=26*vertex
    required=3*comb(26,3)
    assert required-upper==F(2743,396)
    print("edge records, tight",records,ties)
    print("least positive edge slack",F(least,scale))
    print("ordered color-degree pairs, tight",26,vertex_zero)
    print("upper, required, gap",upper,required,required-upper)


if __name__ == "__main__":
    main()
