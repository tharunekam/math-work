"""Check every third-angle pivot and the nonzero first projections."""
import sympy as sp
from thirteen_multi_algebra import rows,angular_coordinates,model,trigpoly,x,y,z
def run():
    count=0
    for J,K,b,r,sz in rows('thirteen_six_seven_ranks.txt'):
        if J not in [(0,3),(0,1,2,3)] or K!=(0,3) or ''.join(map(str,b))!='2203302201110':
            continue
        E=model(r,angular_coordinates(J,K,b))
        B=trigpoly(E[0][0]).as_expr()
        assert len(E[0])==1
        for row in E[1:]:
            for g in row:
                assert sp.resultant(B,trigpoly(g).as_expr(),z)!=0
                count+=1
    print('nonzero third-angle resultants',count)
    assert count==8
if __name__=='__main__':
    run()
