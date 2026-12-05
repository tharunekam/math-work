"""Replace the fixed finite lookup tables in the geometric decoder by packed naturals."""
from pathlib import Path
from hashlib import sha256
import re,sys,json
from base_offsets import array,d

def pack(source):
    specs=(('binomials',14),('pairStarts',16),('packedPair',8),('ruleUnits',13),('denseGroups',320),('physical',16))
    for name,width in specs:
        row=array(source,name)
        if max(row).bit_length()>width:raise ValueError('field too small in '+name)
        whole=sum(v<<(width*i) for i,v in enumerate(row))
        pat=r'(?m)^def '+name+r' : Array Nat := #\[.*?\]$'
        source,n=re.subn(pat,f'def {name}Word : Nat := {hex(whole)}',source)
        if n!=1:raise ValueError('unknown source layout for '+name)
    reads=(
     ('binomials.getD (7*n+k) 0','(binomialsWord >>> (14*(7*n+k))) % 16384'),
     ('pairStarts.getD m 0','((pairStartsWord >>> (16*m)) % 65536)'),
     ('pairStarts.getD block 0','((pairStartsWord >>> (16*block)) % 65536)'),
     ('packedPair.getD block 0','((packedPairWord >>> (8*block)) % 256)'),
     ('ruleUnits.getD (j-35744) 0','((ruleUnitsWord >>> (13*(j-35744))) % 8192)'),
     ('((denseGroups.getD (k / 32) 0) >>> (10*(k % 32))) % 1024','(denseGroupsWord >>> (10*k)) % 1024'),
     ('physical.getD i 0','(physicalWord >>> (16*i)) % 65536'))
    for before,after in reads:
        if source.count(before)!=1:raise ValueError('static lookup changed: '+before)
        source=source.replace(before,after)
    return source

def fixed(source,name,n,width):
    word=int(re.search(r'(?m)^def '+name+r'Word : Nat := (0x[0-9a-f]+)$',source)[1],16)
    return [(word>>(i*width))%(1<<width) for i in range(n)]

def main():
    src,out=map(Path,sys.argv[1:]);source=src.read_text();result=pack(source);out.write_text(result)
    print(json.dumps(dict(input=src.name,output=out.name,bytes=len(result.encode()),delta=len(result.encode())-len(source.encode()),sha256=sha256(result.encode()).hexdigest()),indent=2))
if __name__=='__main__':main()
