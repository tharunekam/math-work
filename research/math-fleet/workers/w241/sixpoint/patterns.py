"""Enumerate exactly the admissible six-point restrictions of a hypothetical H2 counterexample."""
from functools import reduce
from itertools import combinations
from operator import and_
from pathlib import Path
import hashlib
import json
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"review"))
from packet_check import truth_column


def patterns(n=6):
    p=range(n);triples=list(combinations(p,3));count=1<<len(triples);all_bits=(1<<count)-1
    columns={t:truth_column(i,count) for i,t in enumerate(triples)}
    valid=all_bits
    for quad in combinations(p,4):
        x,y,z,w=(columns[t] for t in combinations(quad,3))
        xy,yz,zw=(all_bits^(a^b) for a,b in [(x,y),(y,z),(z,w)])
        valid &= (xy&yz)|(xy&zw)|(yz&zw)
    packet_count=valid.bit_count()
    def chain(subset,sign):
        return reduce(and_,(columns[subset[i:i+3]] if sign else all_bits^columns[subset[i:i+3]]
                            for i in range(len(subset)-2)),all_bits)
    for s in combinations(p,5):valid &= all_bits^chain(s,True)
    after_no_true5=valid.bit_count()
    for s in combinations(p,6):valid &= all_bits^chain(s,False)
    after_no_false6=valid.bit_count()
    before_joined=valid
    for a,b in combinations(p,2):
        interior=range(a+1,b)
        for nfalse,ntrue in [(4,4),(5,3)]:
            for lo in combinations(interior,nfalse-2):
                for hi in combinations(interior,ntrue-2):
                    valid &= all_bits^(chain((a,*lo,b),False)&chain((a,*hi,b),True))
    banned=[]
    removed=before_joined & ~valid
    while removed:
        bit=removed & -removed;banned.append(bit.bit_length()-1);removed^=bit
    allowed=[]
    while valid:
        v=valid & -valid;allowed.append(v.bit_length()-1);valid ^= v
    return allowed,{"packet":packet_count,"no_true_5":after_no_true5,"no_false_6":after_no_false6,"no_joined":len(allowed),"banned_joined_patterns":banned}


if __name__=="__main__":
    allowed,record=patterns();out=Path(sys.argv[1]);out.write_text("".join(str(x)+"\n" for x in allowed))
    print(json.dumps(dict(record,sha256=hashlib.sha256(out.read_bytes()).hexdigest())))
