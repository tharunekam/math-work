"""All rational squared-distance ratios in five-site, three-distance general position."""
from fractions import Fraction as F
from itertools import product
from sympy import factorint
from classify_k5_three import representatives,root_cells,distance_to,edges,triangles,heron,sqr,key
import json

def main():
    shapes={};cases=0;positive=0
    for w in representatives():
        points,curves=root_cells(w);assert not curves
        for X,Y in points:
            cases+=1
            d=lambda i,j:(F(1),X,Y)[distance_to(i,j,w)]
            if any(heron(d(i,j),d(i,k),d(j,k))<=0 for i,j,k in triangles):continue
            positive+=1;coords=[];fields=[]
            for i in range(2,5):
                a=(1+d(0,i)-d(1,i))/2
                B=d(0,i)-a*a
                D=1
                for q,e in factorint(B.numerator*B.denominator).items():
                    if e%2:D*=q
                b=sqr(B/D);assert b is not None
                fields.append(D);coords.append((a,b))
            if len(set(fields))!=1:continue
            D=fields[0]
            for sign in product([1,-1],repeat=2):
                V=[(F(0),F(0)),(F(1),F(0))]+[(a,b*s) for (a,b),s in zip(coords,(1,)+sign)]
                if all((V[i][0]-V[j][0])**2+D*(V[i][1]-V[j][1])**2==d(i,j) for i,j in edges):
                    shapes[key(w,X,Y)]=dict(d=int(D),word=w,coordinates=[[str(z) for z in v] for v in V]);break
    print(json.dumps({'rational_candidates':cases,'all_triangle_areas_positive':positive,'shapes':list(shapes.values())},sort_keys=True))
if __name__=='__main__':main()
