"""Exhaust all one-literal row systems on four axes, with external literals represented too."""
from itertools import product,combinations


def compatible(i,j,li,lj):
    # One chosen literal per active row. Outside consistency holds unless
    # their literals refer to the same external-to-the-pair bit with opposite signs.
    a,s = li
    b,t = lj
    return a==j or b==i or (a==b and s!=t)


def check_active_four():
    # Each of four rows can name at most one external coordinate. Renaming
    # the distinct external coordinates into slots 4,...,7 covers all cases.
    allowed=[[(j,s) for j in range(8) if j!=i for s in range(2)] for i in range(4)]
    count=0
    for choices in product(*allowed):
        assert not all(compatible(i,j,choices[i],choices[j]) for i,j in combinations(range(4),2))
        count+=1
    return count


def example():
    absent=[(0b110,0b000),(0b101,0b100),(0b011,0b011)]
    row=[[int(x & mask != target) for x in range(8)] for mask,target in absent]
    degrees=[sum(r[x] for r in row) for x in range(8)]
    faces=[]
    for i,j in combinations(range(3),2):
        for x in range(8):
            if x & ((1<<i)|(1<<j)):
                continue
            faces.append(row[i][x]+row[i][x^(1<<j)]+row[j][x]+row[j][x^(1<<i)])
    assert sum(degrees)==18 and faces==[3]*6
    return degrees


if __name__=="__main__":
    print("four-direction literal systems excluded",check_active_four())
    print("three-axis extremal witness vertex degrees",example())
