"""Independently decode a candidate and reconstruct and strictly verify every RUP derivation."""
from pathlib import Path
from itertools import combinations
from hashlib import sha256
import argparse, json, re, subprocess, tempfile, time

ROOT = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError('Enable Python assertions when replaying.')
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('candidate',nargs='?',type=Path,default=next((ROOT/'candidate').glob('*.lean')))
parser.add_argument('--cxx',default='c++')
options=parser.parse_args(); candidate=options.candidate; s=candidate.read_text()
record=json.loads((ROOT/'evidence/candidate-info.json').read_bytes())
assert sha256(candidate.read_bytes()).hexdigest()==record['full_lean_sha256']
def arr(name):
    return [int(x,0) for x in re.search(r'^def '+name+r' : Array Nat := #\[([^\n]*)\]$',s,re.M)[1].split(',') if x]
def table(k):
    arrays=[(int(i),a) for i,a in re.findall(r'^def '+k+r'(\d+) : Array Nat := #\[([^\n]*)\]$',s,re.M)]
    assert [i for i,_ in arrays] == list(range(len(arrays)))
    result=[]
    for _,a in arrays:result.extend(int(x,0) for x in a.split(',') if x)
    return result
def parse_encoding(key):
    import functools
    find=lambda pattern:re.search(pattern,s,re.S)
    fu,depth=map(int,find(r'(?:def db|def hints) [^\n]*?'+key+r'Tokens (\d+) [^\n]*?'+key+r'Expand (\d+)').groups())
    first=int(find('def '+key+r'Expand[^\n]*\n.*?if t < (\d+) then').group(1))
    width=int(find('let pair := '+key+r'PairRead [^\n]*?>>> \((\d+)').group(1))//2
    hi_width=int(find(r'def '+key+r'Symbol.*?>>> \((\d+)').group(1))
    lowrad=int(find('let h := '+key+r'Symbol.*?\(h \* (\d+) \+').group(1));width_lo=lowrad.bit_length()-1
    assert lowrad==1<<width_lo
    cuts=arr(key+'Cut'); offsets=arr(key+'Offset')
    alph=table(key+'Hi'); dictionary=table(key+'Pair')
    @functools.lru_cache(maxsize=None)
    def exp(k,dep):
        if k<first:return (k,)
        assert dep>0
        j=k-first; packed=dictionary[j//16]>>(2*width*(j%16))
        lo=packed% (1<<width); hi=(packed>>width)%(1<<width);assert lo<k and hi<k
        return exp(lo,dep-1)+exp(hi,dep-1)
    rows=[]
    for val in table(key):
        orig=[]; fuel=fu
        while val>1:
            assert fuel>0
            code=0
            for n in range(1,len(cuts)):
                code=2*code+(val&1);val//=2
                if code<cuts[n]:break
            else:raise ValueError('missing canonical Huffman symbol')
            j=code-offsets[n];assert j>=0
            sym=(alph[j//32]>>(hi_width*(j%32)))% (1<<hi_width)
            token=sym*lowrad+val%lowrad;val//=lowrad
            orig.extend(exp(token,depth));fuel-=1
        assert val==1
        rows.append(orig)
    return rows
base=record['base'];rows=parse_encoding('lit');assert len(rows)==record['total'] and not rows[-1]
physical=arr('physical')
def col(a,b,c):return 256*a+16*b+c
def aux(t,a,b):return 4096+256*t+16*a+b
def encode(c,b):return 2*c+int(b)
legal=set()
for a,b,c,d in combinations(range(16),4):
    seq=(col(a,b,c),col(a,b,d),col(a,c,d),col(b,c,d))
    for x,y,z in combinations(seq,3):
        for bit in (0,1):legal.add((encode(x,bit),encode(y,1-bit),encode(z,bit)))
for a,b,c,d,e in combinations(range(16),5):legal.add(tuple(encode(x,0) for x in (col(a,b,c),col(b,c,d),col(c,d,e))))
for a,b,c,d,e,f in combinations(range(16),6):legal.add(tuple(encode(x,1) for x in (col(a,b,c),col(b,c,d),col(c,d,e),col(d,e,f))))
for a,b in combinations(range(16),2):
    legal.add((encode(aux(3,a,b),0),encode(aux(2,a,b),0)));legal.add((encode(aux(1,a,b),0),encode(aux(4,a,b),0)))
    for x in range(a+1,b):legal.add((encode(col(a,x,b),0),encode(aux(1,a,b),1)))
    for x,y in combinations(range(a+1,b),2):
        for bit,tag in ((0,3),(1,2)):legal.add((encode(col(a,x,y),bit),encode(col(x,y,b),bit),encode(aux(tag,a,b),1)))
    for x,y,z in combinations(range(a+1,b),3):legal.add((encode(col(a,x,y),1),encode(col(x,y,z),1),encode(col(y,z,b),1),encode(aux(4,a,b),1)))
units=[(6, 7, 8, True), (7, 8, 9, False), (6, 7, 9, False), (6, 8, 9, False), (4, 5, 6, False), (3, 4, 5, True), (7, 9, 10, True)]
actually=[(int(a),int(b),int(c),str(z)=='true') for a,b,c,z in re.findall(r'\(\((\d+),(\d+),(\d+)\),(true|false)\)',re.search(r'^def units : .*$',s,re.M)[0])]
assert units==actually
for a,b,c,z in units:legal.add((encode(col(a,b,c),z),))
assert len(legal)==35751
for i,row in enumerate(rows[:base]):
    assert tuple(encode(physical[k//2],k%2) for k in row) in legal,(i,row)

assert len(set(physical))==len(physical)
serialized=f'{base} {len(rows)} {2*len(physical)}\n'+''.join(' '.join(map(str,[len(row),*row]))+'\n' for row in rows)
with tempfile.TemporaryDirectory() as tmp:
    binary=Path(tmp)/'replay'
    subprocess.run([options.cxx,'-std=c++17','-O3',ROOT/'full_replay.cpp','-o',binary],check=True)
    p=subprocess.run([binary],input=serialized,text=True,capture_output=True,check=True)
result=json.loads(p.stdout)
receipt=json.loads((ROOT/'evidence/full-replay.json').read_bytes())
assert all(receipt[k]==v for k,v in result.items())
print(json.dumps({'source_sha256':record['full_lean_sha256'],'geometry_rows':base,**result},indent=2))
