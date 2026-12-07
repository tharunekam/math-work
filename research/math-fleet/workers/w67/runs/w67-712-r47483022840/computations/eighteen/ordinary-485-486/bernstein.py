from fractions import Fraction
from math import isqrt

def polynomial(row):
    k,tail,b,c,d=row
    value=((5*k+b)*k+c)*k+d
    slope=(15*k+2*b)*k+c
    quad=15*k+b
    if tail:
        a=(3*value,slope,quad,15)
    else:
        a=(3*value,3*value+slope,3*value+2*slope+quad,3*(value+slope+quad+5))
    def bernstein(ctrl,depth=0):
        x,y,z,w=ctrl
        if min(ctrl)>=0:return depth
        if min(x,w)<0:raise ValueError('negative endpoint')
        if depth==24:
            # A rational double zero can prevent dyadic separation. Factor the
            # original cubic exactly and verify its remaining linear factor.
            disc=b*b-15*c
            assert disc>=0
            root=isqrt(disc)
            assert root*root==disc
            s=Fraction(-b+root,15)
            assert ((5*s+b)*s+c)*s+d==0
            assert c==-2*b*s-15*s*s and d==(b+10*s)*s*s
            assert 5*k+b+10*s>=0
            return depth
        mid=x+3*y+3*z+w
        return max(bernstein((8*x,4*(x+y),2*(x+2*y+z),mid),depth+1),
                   bernstein((mid,2*(y+2*z+w),4*(z+w),8*w),depth+1))
    return bernstein(a)

