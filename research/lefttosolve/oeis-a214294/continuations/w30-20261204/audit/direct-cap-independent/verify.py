"""Cross-check cap catalogues by sweeping right to left, with explicit five-cell tiles."""
import argparse
import base64
from collections import defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import zlib


def mask_candidates(masks):
    # A candidate must hit every one of the separately established physical corner cuts.
    cover = [0]*256
    for i, cells in enumerate(masks):
        for r,c in cells:
            assert 0 <= r < 16 and 0 <= c < 16
            cover[16*r+c] |= 1 << i
    full = (1 << len(masks))-1
    assert all(mask != full for mask in cover)
    pairs = [p for p in combinations(range(256),2) if (cover[p[0]]|cover[p[1]]) == full]
    triples = [p for p in combinations(range(256),3) if (cover[p[0]]|cover[p[1]]|cover[p[2]]) == full]
    def coords(pattern, right):
        return tuple((i//16,32-i%16 if right else i%16) for i in pattern)
    four = [coords(a,False)+coords(b,True) for a in pairs for b in pairs]
    five = [p+((r,16),) for p in four for r in range(16)]
    five.extend(coords(a,False)+coords(b,True) for a in pairs for b in triples)
    return four,five


class RightSweep:
    def __init__(self,k):
        self.height=k
        self.core=(1<<k)-1
        self.width=k+2
        self.lane=(1<<self.width)-1
        tiles=[]
        for elbow_r in range(k+2):
            for elbow_c in [0,2]:
                for direction in [-1,1]:
                    tip=elbow_r+2*direction
                    if not 0<=tip<k+2:
                        continue
                    points={(elbow_r,c) for c in range(3)}
                    points.update((elbow_r+i*direction,elbow_c) for i in range(3))
                    assert len(points)==5 and min(r for r,c in points)<k
                    # Lane 0 is the right column, lane 2 is the left column.
                    tiles.append(sum(1<<(r+(2-c)*self.width) for r,c in points))
        assert len(set(tiles))==4*k
        groups={0}
        for tile in tiles:
            groups.update([mask|tile for mask in groups if mask&tile==0])
        self.index=defaultdict(list)
        for group in groups:
            self.index[group & self.core].append(group)
        self.groups=len(groups)

    def column(self,c,holes):
        return self.core ^ sum(1<<r for r,j in holes if j==c and r<self.height)

    def moves(self,state,required,tail):
        need=required ^ (state & self.core)
        if state & self.core & ~required:
            return
        for group in ((0,) if tail else self.index.get(need,())):
            if group & state:
                continue
            occupied=state|group
            if occupied & self.core == required:
                yield occupied>>self.width, (occupied & self.lane)>>self.height

    def accept_all(self,patterns):
        @lru_cache(None)
        def step(states,required,tail):
            return frozenset(n for s in states for n,_ in self.moves(s,required,tail))
        accepted=[]
        for holes in patterns:
            states=frozenset([0])
            for c in reversed(range(33)):
                states=step(states,self.column(c,holes),c<2)
                if not states:
                    break
            if 0 in states:
                accepted.append(holes)
        return accepted

    def interfaces(self,holes):
        # Reverse recursion memoizes valid *completed* suffixes, including dead branches.
        targets=[self.column(c,holes) for c in range(33)]
        @lru_cache(None)
        def remaining(c,state):
            if c<0:
                return frozenset([0]) if state==0 else frozenset()
            result=set()
            for n,overhang in self.moves(state,targets[c],c<2):
                bits=((overhang&1)<<c)|((overhang>>1)<<(33+c))
                result.update(suffix|bits for suffix in remaining(c-1,n))
            return frozenset(result)
        return remaining(32,0)


def check(old, lifted, result, interfaces):
    pins=["2c51d0e8e1e1ccf37f7f2bbb55428671bbbb6518d001606cba26e68a20a4c662",
          "af1226c72798a25c1c290dc8e3d5280815309bfe9bedc0604721e649225d0754",
          "248f9b8636ce1491ce58a770f56343d878ad9ec29382e0187dfeccb6ff43087b"]
    assert [sha256(p.read_bytes()).hexdigest() for p in (old,lifted,result)]==pins
    reference=json.loads(result.read_bytes())
    four,five=mask_candidates(json.loads(old.read_bytes())+json.loads(lifted.read_bytes()))
    assert (len(four),len(five))==(16,13744)
    all4,all5=list(four),list(five)
    first4=dict.fromkeys(four,17);first5=dict.fromkeys(five,17)
    history=[]
    for k in range(1,17):
        sweep=RightSweep(k)
        next4=sweep.accept_all(four);next5=sweep.accept_all(five)
        for p in set(four)-set(next4):first4[p]=k
        for p in set(five)-set(next5):first5[p]=k
        four,five=next4,next5
        history.append([k,len(four),len(five),sweep.groups])
    for name,order,first in [('four',all4,first4),('five',all5,first5)]:
        assert bytes(first[p] for p in order)==zlib.decompress(base64.b64decode(reference[name+'_first_rejected']))
    assert not four and len(five)==6
    reflected=lambda p:tuple(sorted((r,32-c) for r,c in p))
    physical={tuple(sorted(p)) for p in five}|{reflected(p) for p in five}
    assert len(physical)==12
    counts=[]
    sets_by_case=[]
    all_masks=set()
    for p,entry in zip(five,reference['direct']):
        assert p==tuple(map(tuple,entry['holes']))
        masks=sweep.interfaces(p)
        assert masks=={int(x,16) for x in entry['masks']}
        counts.append(len(masks))
        all_masks.update(masks)
        sets_by_case.append(masks)
    def reflect_mask(mask):
        return sum(((mask>>(33*r+c))&1)<<(33*r+32-c) for r in range(2) for c in range(33))
    total_masks=all_masks|{reflect_mask(mask) for mask in all_masks}
    assert sum(counts)==len(all_masks)==299 and len(total_masks)==598
    interface_sha="efd6f4c6fd4b2c56cf615f24765d6a8b11b67d7aded90e77a33cff5d4f3353ef"
    assert sha256(interfaces.read_bytes()).hexdigest()==interface_sha
    archived=[set() for _ in range(6)]
    for line in interfaces.read_text().splitlines():
        mask,indices=line.split()
        for index in indices.split(','):
            archived[int(index.split(':')[0])].add(int(mask,16))
    classes=[]
    for masks in sets_by_case:
        reflected={reflect_mask(m) for m in masks}
        matches=[(i,flip) for i,a in enumerate(archived) for flip,ms in ((False,masks),(True,reflected)) if a==ms]
        assert len(matches)==1
        classes.append(matches[0])
    assert len({i for i,flip in classes})==6
    return {'source_output_sha256':pins[2],'archived_interface_sha256':interface_sha,
            'archived_class_and_reflection':classes,'corner_mask_sha256':pins[:2],
            'four_initial':16,'five_initial':13744,'all_first_failure_bytes_match':True,
            'hole_patterns_with_reflections':len(physical),'distinct_oriented_interfaces':len(total_masks),'canonical_interface_counts':counts,
            'depth_four_five_groups':history}


if __name__=='__main__':
    p=argparse.ArgumentParser()
    for name in ('old','lifted','result','interfaces'):
        p.add_argument(name,type=Path)
    args=p.parse_args()
    print(json.dumps(check(args.old,args.lifted,args.result,args.interfaces),indent=2))
