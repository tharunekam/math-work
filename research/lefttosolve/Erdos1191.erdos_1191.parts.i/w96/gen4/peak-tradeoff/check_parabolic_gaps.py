"""Check the two parabolic-window identities by direct sparse convolution."""
from collections import Counter


def audit(limit=16):
    tested = nonglobal = 0
    for mask in range(1 << (limit-1)):
        marks = [0] + [i for i in range(1,limit) if mask >> (i-1) & 1]
        gaps = Counter(y-x for i,x in enumerate(marks) for y in marks[i+1:])
        n = 0
        while gaps[n+1] == 1:
            n += 1
        for horizon in range(1,n+1):
            u = [j*(horizon+1-j) for j in range(1,horizon+1)]
            # This integer window is twice the u in the proof.
            mass = sum(u)
            energy = sum((a-b)**2 for a,b in zip([0]+u,u+[0]))
            assert 2*mass == energy == horizon*(horizon+1)*(horizon+2)//3
            w = [0]*(max(marks)+horizon)
            for a in marks:
                for j,value in enumerate(u):
                    w[a+j] += value
            total = sum(x*x for x in w)
            derivative = sum((a-b)**2 for a,b in zip([0]+w,w+[0]))
            assert total == mass**2+(len(marks)-1)*sum(x*x for x in u)
            assert derivative == (len(marks)-1)*energy
            assert 6*total-derivative >= 6*mass**2
            tested += 1
            nonglobal += any(v>1 for v in gaps.values())
    return tested, nonglobal


if __name__ == '__main__':
    print(audit())
