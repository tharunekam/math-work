"""Independent signed-native geometry partition for the degree-272 certificate.

python3 verify-19-29-21-partition.py rows.bin
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from struct import Struct
import sys

def main():
    data=Path(sys.argv[1]).read_bytes()
    assert sha256(data).hexdigest()=='1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5'
    rows={19:[],29:[],21:[]}
    for s,i,*r in Struct('<BH'+'HH'*13).iter_unpack(data):
        if s in rows: rows[s].append((frozenset(r[::2]),frozenset(d for d,t in zip(r[::2],r[1::2]) if not t)))
    A,B,C=(rows[s] for s in (19,29,21))
    assert (len(A),len(B),len(C))==(515,696,823)
    def common(a,b):
        shared=a[0]&b[0]
        if not shared:return 0
        if len(shared)>1 or not shared<=a[1]&b[1]:return -1
        return next(iter(shared))
    def possible(group):
        # Zero or one common short. Every bit is an index of a particular signed third row.
        ans=[]
        for row in group:
            bits=[0,0]
            for k,c in enumerate(C):
                x=common(row,c)
                if x>=0:bits[x>0]|=1<<k
            ans.append(bits)
        return ans
    AC=possible(A);BC=possible(B)
    with_axis={}
    for i,(axes,_) in enumerate(C):
        for d in axes:with_axis[d]=with_axis.get(d,0)|(1<<i)
    totals=Counter()
    for i,a in enumerate(A):
        for j,b in enumerate(B):
            d=common(a,b)
            if d<0:continue
            for u in (0,1):
                for v in (0,1):
                    z=AC[i][u]&BC[j][v]
                    n=30-(d>0)-u-v
                    totals[n]+=z.bit_count()
                    if d and u and v:
                        coincident=(z&with_axis.get(d,0)).bit_count()
                        totals[n]-=coincident;totals[n+1]+=coincident
    sizes=[totals[n] for n in (27,28,29,30)]
    total=len(A)*len(B)*len(C)
    excluded=total-sum(sizes)
    assert sizes==[6318,406211,18856529,196948469] and excluded==78778593
    print('rows',len(A),len(B),len(C),'total',total,'physically_excluded',excluded,'compatible_by_number_of_additional_axes',*sizes)
if __name__=='__main__':main()
