from plane_five import candidates, test
from collections import Counter
from itertools import permutations

def image(i,omit):
    row, ix=divmod(i,27);a,b,c=ix//9,ix//3%3,ix%3
    coords=[a,b,c,0]
    if row==2:
        if omit!=3:
            v=[coords[k] for k in range(3) if k!=omit]
            return (row,(v[1]-v[0])%3),1
        return (row,b,c),3
    if omit==3:return (row,(b-a)%3,(c-a)%3),1
    return (row,*(coords[k] for k in range(3) if k!=omit)),1
def certify(s):
    for o in [0,1,2,3]:
        M={}
        for i,m in s:
            k,e=image(i,o)
            M[k]=max(M.get(k,0),(m+e-1)//e)
        if sum(M.values())<=2:return ('visible',o)
    return ('open',)
if __name__=='__main__':
    C=candidates(test(103,7))
    print(Counter(certify(s) for s in C))
    for s in C:
        if certify(s)==('open',):print(s)
