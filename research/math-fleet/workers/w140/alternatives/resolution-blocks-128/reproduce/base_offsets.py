"""Speed up untrusted indexing of the geometric clause table with packed frame-of-reference numerals."""
from argparse import ArgumentParser
from pathlib import Path
from collections import Counter
from hashlib import sha256
import json, re,sys
d=Path(__file__).resolve().parent
sys.path.insert(0, str(d.parents[2] / 'rule-pool-8' / 'reproduce'))
from encoding import table
from inputs import array,chunks

def original_ids(source):
    base=array(source,'baseOff')
    masks=chunks(source,'baseMask',len(base),64)
    out=[]
    for first,m in zip(base,masks):
        while m:
            low=m & -m
            out.append(first+low.bit_length()-1)
            m^=low
    if out!=sorted(set(out)):
        raise ValueError('geometric clause IDs are not strictly increasing')
    return out


def packed_ids(ids, group, page):
    packed=[]
    for i in range(0,len(ids),group):
        region=ids[i:i+group]; first=region[0]
        gaps=[v-first-n for n,v in enumerate(region)]
        width=max(gaps).bit_length()
        if first.bit_length()>16 or width>=16:raise ValueError('index width exceeded')
        packed.append(first+(width<<16)+sum(v<<(20+n*width) for n,v in enumerate(gaps)))
    data='\n'.join(table('baseFrame',packed,page))+'\n'
    code=f"""def originalBase (i : Nat) : Nat :=
  let frame := baseFrameRead (i / {group})
  let position := i % {group}
  let width := (frame >>> 16) % 16
  (frame % 65536) + position + ((frame >>> (20 + position*width)) % (1 <<< width))

"""
    return data,code


def replace(source,group=0,page=32):
    old=original_ids(source);a=source.index('def baseMask0 :');b=source.index('def binomials',a)
    p=source.index('def originalBase (i : Nat)');q=source.index('def chooseSmall',p)
    if not group:group=min((8,12,16,20,24,32,40,48,64),key=lambda n:sum(map(len,packed_ids(old,n,page))))
    data,code=packed_ids(old,group,page)
    out=source[:a]+data+source[b:p]+code+source[q:]
    return out,group

def decode(source,n):
    m=re.search(r'let frame := baseFrameRead \(i / (\d+)\)\n  let position := i % (\d+)',source);g=int(m[1])
    if g!=int(m[2]):raise ValueError('inconsistent frame group')
    read=source[source.index('def baseFrameRead'):].splitlines()[0]
    pg=int(re.search(r'getD \(i % (\d+)\) 0$',read)[1])
    frames=chunks(source,'baseFrame',(n+g-1)//g,pg)
    ans=[]
    for i in range(n):
        word=frames[i//g]; w=(word>>16)%16
        ans.append(word%65536+i%g+((word>>(20+(i%g)*w))%(1<<w)))
    return ans

def main():
    parser=ArgumentParser(description=__doc__);parser.add_argument('source',type=Path);parser.add_argument('out',type=Path)
    parser.add_argument('--group',type=int,default=0);parser.add_argument('--page',type=int,default=32)
    p=parser.parse_args();source=p.source.read_text();old=original_ids(source);out,g=replace(source,p.group,p.page)
    if decode(out,len(old))!=old:raise ValueError('source readback disagrees')
    p.out.write_text(out);print(json.dumps(dict(source_file=p.source.name,output_file=p.out.name,group=g,source_bytes=p.source.stat().st_size,bytes=len(out.encode()),delta=len(out.encode())-len(source.encode()),rule_ids_verified=len(old),sha256=sha256(out.encode()).hexdigest()),indent=2))
if __name__=='__main__':main()
