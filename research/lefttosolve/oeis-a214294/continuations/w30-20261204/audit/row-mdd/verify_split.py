"""Check the entire split-cap envelope without the generator or its elimination archive."""
from functools import lru_cache
import hashlib
import itertools
import json
from pathlib import Path
import sys
import time
import zlib

from verify_row_mdd import Input, parse_inclusions

SUMS = ('2c51d0e8e1e1ccf37f7f2bbb55428671bbbb6518d001606cba26e68a20a4c662',
        'af1226c72798a25c1c290dc8e3d5280815309bfe9bedc0604721e649225d0754')

def all_caps(paths):
    incidence = [0]*256
    count = 0
    for path,expected in zip(paths,SUMS):
        raw = path.read_bytes()
        assert hashlib.sha256(raw).hexdigest() == expected
        for mask in json.loads(raw):
            assert mask and len(mask) == len({tuple(p) for p in mask})
            for r,c in mask:
                assert 0<=r<16 and 0<=c<16
                incidence[16*r+c] |= 1 << count
            count += 1
    assert count==60
    all_hit = (1<<count)-1
    def good(t):
        mask=0
        for i in t:
            mask |= incidence[i]
        return mask==all_hit
    pairs=[p for p in itertools.combinations(range(256),2) if good(p)]
    triples=[p for p in itertools.combinations(range(256),3) if good(p)]
    assert (len(pairs),len(triples))==(4,3372)
    def join(left,right):
        return tuple(divmod(i,16) for i in left)+tuple((i//16,32-i%16) for i in right)
    four=[join(a,b) for a in pairs for b in pairs]
    five=[f+((r,16),) for f in four for r in range(16)]
    five.extend(join(a,b) for a in pairs for b in triples)
    return four,five

def validate(data,files):
    assert data[:4]==b'RSC1'
    stream=Input(data[4:])
    sections=[]
    for _ in range(5):
        length=stream.nat()
        assert length<=len(stream.b)-stream.i
        sections.append(stream.b[stream.i:stream.i+length])
        stream.i+=length
    stream.end()
    nodes,levels,blank,moves,stats=parse_inclusions(*sections[:2])
    @lru_cache(None)
    def seam(left,right,req16,req17):
        if left==0 or right==0:return False
        if left==1 or right==1:return left==right==1
        assert levels[left]==levels[right]
        for i,lch in enumerate(nodes[left]):
            if not lch:continue
            for j,rch in enumerate(nodes[right]):
                if not rch:continue
                # West digit refers to (16,17), east digit refers to (17,16).
                w16,w17=i%2,i//2
                e17,e16=j%2,j//2
                if w16+e16>1 or w17+e17>1:continue
                if levels[left]>2 and (w16+e16!=req16%2 or w17+e17!=req17%2):continue
                if seam(lch,rch,req16//2,req17//2):return True
        return False
    rd=Input(sections[2]);n=rd.nat();joined={}
    for _ in range(n):
        left,right,u,tag=(rd.nat() for _ in range(4))
        assert left<len(nodes) and right<len(nodes)
        v,live=divmod(tag,2)
        key=(left,right,u,v)
        assert key not in joined and seam(*key)==bool(live)
        joined[key]=live
    rd.end()
    domain=all_caps(files)
    positives=[]
    # The height is a hint; exhaustion of each individual complete domain is checked here.
    for f,(candidates,hints) in enumerate(zip(domain,sections[3:])):
        assert len(hints)==len(candidates)
        for i,(holes,hint) in enumerate(zip(candidates,hints)):
            assert 1<=hint<=17
            h=min(hint,16)
            targets=[(1<<h)-1]*33
            for r,c in holes:
                if r<h:targets[c]&=~(1<<r)
            def frontier(columns):
                x=blank[h+2]
                for j in columns:
                    if not x:break
                    x=moves[x,targets[j],0]
                return x
            a=frontier(range(16))
            b=frontier(range(32,17,-1)) if a else 0
            answer=joined[a,b,targets[16],targets[17]]
            assert bool(answer)==(hint==17)
            if answer:positives.append([f,i])
    assert positives==[[1,i] for i in (2427,4728,5235,5670,11149,11635)]
    return dict(**stats,join_records=n,join_subproblems=seam.cache_info().currsize,
                enumerated=list(map(len,domain)),surviving_caps=positives,
                section_sizes=list(map(len,sections)))
def main():
    packet,old,lift,out=map(Path,sys.argv[1:])
    wire=packet.read_bytes();data=zlib.decompress(wire);started=time.monotonic()
    report=validate(data,(old,lift))
    report.update(raw_sha256=hashlib.sha256(data).hexdigest(),file_sha256=hashlib.sha256(wire).hexdigest(),
                  bytes=len(data),compressed_bytes=len(wire),wall_seconds=time.monotonic()-started)
    out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
if __name__=='__main__':main()
