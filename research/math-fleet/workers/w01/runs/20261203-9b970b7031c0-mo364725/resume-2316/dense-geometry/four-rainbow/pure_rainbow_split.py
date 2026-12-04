"""Two exact two-row exchange tetrahedra after pure/rainbow pivots."""
from itertools import combinations
import json

def det(a,b,c):
    return a[0]*(b[1]*c[2]-b[2]*c[1])-b[0]*(a[1]*c[2]-a[2]*c[1])+c[0]*(a[1]*b[2]-a[2]*b[1])

def run():
    result=[]
    for isolated in range(4):
        x,y,z,w=(int(i==isolated) for i in range(4))
        for h in range(2):
            cs=((1,2,x+y),(1,-2,-z-w),(0,2,x+z),(0,-2,-y-w),
                (2,1,h),(-2,1,h),(2,0,0),(0,0,1))
            units=[(choice,det(*(cs[k] for k in choice))) for choice in combinations(range(8),3)]
            units=[(c,v) for c,v in units if abs(v)==1]
            assert units
            result.append(dict(isolated=isolated,h=h,unit_minors=units))
    return result

if __name__=='__main__':
    print(json.dumps(run(),indent=2))
