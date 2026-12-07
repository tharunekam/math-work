"""Enumerate every low-block-count exact cover of the five N=51 complementary inventories."""
import json
import subprocess
import sys
from functools import lru_cache

SMALL = [
    0x48583030db0bf, 0x485830315a87f, 0x485830303ebfb, 0x4858303152edf,
    0x485820327feff,
]

def rectangular_covers(catalog, small):
    target=((1<<51)-1)^small
    raw=subprocess.check_output([catalog,format(target,"x"),"100000"],text=True)
    lines=raw.splitlines()
    assert "full 0" in lines[0] and "capped" not in lines
    blocks=[]
    for line in lines[1:]:
        mark,w,h,mask=line.split()
        assert mark=="rect"
        blocks.append((int(mask,16),int(w),int(h)))
    index={k:[i for i,(mask,_,_) in enumerate(blocks) if mask&(1<<(k-1))]
           for k in range(1,52) if target&(1<<(k-1))}
    @lru_cache(None)
    def minimum(mask):
        if not mask:return 0
        k=(mask&-mask).bit_length()
        return 1+min(minimum(mask^blocks[i][0]) for i in index[k]
                     if (mask&blocks[i][0])==blocks[i][0])
    maximum=min(minimum(target)+2,15)
    def walk(mask,chosen):
        if len(chosen)+minimum(mask)>maximum:return
        if not mask:
            yield chosen
            return
        for i in index[(mask&-mask).bit_length()]:
            block=blocks[i]
            if (block[0]&mask)==block[0]:
                yield from walk(mask^block[0],chosen+[block])
    yield from walk(target,[])

def main(catalog,packer):
    idx=0
    for small in SMALL:
        for blocks in rectangular_covers(catalog,small):
            dims=[part for mask,w,h in blocks for part in (format(mask,"x"),str(w),str(h))]
            case=" ".join([str(idx),str(len(blocks)),*dims])
            def search(budget):
                return subprocess.check_output([packer,str(budget)],input=case,text=True).strip()
            first=search(500000)
            last=search(25000000) if "partial" in first else first
            print(json.dumps([hex(small),len(blocks),first,last]),flush=True)
            idx+=1

if __name__=="__main__":
    main(*sys.argv[1:])
