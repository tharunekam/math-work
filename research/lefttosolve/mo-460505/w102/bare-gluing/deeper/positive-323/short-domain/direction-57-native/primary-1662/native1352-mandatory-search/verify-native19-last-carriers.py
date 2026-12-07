"""Replay the last-native-carrier calculation against the complete original 226-row scope."""
from pathlib import Path
from urllib.request import urlopen
import base64, hashlib, json, struct, sys, zlib

N=2187
def add(a,b):
    v=0
    for k in range(7):
        a,x=divmod(a,3);b,y=divmod(b,3);v+=(x+y)%3*3**k
    return v
def axis(x):return min(x,add(x,x))
def signed(d,t):
    return tuple(sorted({axis(d),axis(add(d,t)),axis(add(d,add(t,t)))}))
def main():
    data=Path(sys.argv[1]);meta=json.loads(Path(sys.argv[2]).read_bytes());dst=Path(sys.argv[3])
    check=lambda b:hashlib.sha256(b).hexdigest()
    rows=(data/'rows.bin').read_bytes();assert check(rows)=='1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5'
    U=bytearray(36*1024);aa=set()
    for m,i in (map(int,l.split()) for l in (data/'authorized.tsv').read_text().splitlines()):
        k=8192*m+i;U[k//8]|=1<<(k%8)
        if m==19:aa.add(i)
    assert len(aa)==226 and check(U)=='f22d3c5c3fe7215552c637a60a843391e68ece893dd71835346b8339ac349fa1'
    known=Path('classes/native-loop/d393-source.json')
    if not known.exists():
        p='research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-861356/native-2971-support5/full-signed-d393-1553757.json'
        known.write_bytes(urlopen('https://raw.githubusercontent.com/tharunekam/math-work/a522992e54b880cbaffc7fbf10cd10da59ab8d46/'+p,timeout=40).read())
    obj=json.loads(known.read_bytes());bits=bytearray(zlib.decompress(base64.b64decode(obj['bitmask_zlib_base64'])));assert check(bits)=='672be4e446299f63f45be6e4bc2f1686f33d6f8792f363f2a245ce947d3a342f'
    ro=set(meta['old131']);done=set(meta['done']);assert len(ro)==131 and ro>=done and set(meta['pending'])==ro-done
    table={}
    for m,i,*cells in struct.iter_unpack('<BH26H',rows):
        if m!=19 or i not in aa:continue
        for d,t in zip(cells[::2],cells[1::2]):
            if not t:continue
            arms=signed(d,t);assert len(arms)==3
            nonshort=sorted((set(arms)|{axis(t)})&{35,89,135})
            if not nonshort:continue
            if any(bits[(a*N+t)//8]>>(a*N+t)%8&1 for a in arms):continue
            key=arms[0]*N+t
            if key not in table:table[key]=[arms,t,nonshort,set()]
            table[key][3].add(i)
    out=[];prev=set(meta['prior_known_keys']);present=set()
    for k,(axes,t,mark,all_ids) in sorted(table.items()):
        inc=all_ids&ro
        if not inc or not inc<=done:continue
        present.add(k)
        for d in axes:
            v=N*d+t;assert not (bits[v//8]>>(v%8)&1);bits[v//8]|=1<<(v%8)
        if k not in prev:out.append({'key':k,'axes':axes,'signed_total':t,'original_nonshorts':mark,'original_226_carriers':sorted(all_ids),'original_131_carriers':sorted(inc)})
    assert prev<=present
    result={'condition':'D(393)=1865, equivalently original donor 7#1352','working_prior_cell_count':1553757+3*len(prev),'additional_long_families':out,'new_cells':3*len(out),'current_cells':sum(v.bit_count() for v in bits),'mask_sha256':check(bits),'input_original_cases':len(aa),'old131':sorted(ro),'excluded_compulsory_cases':sorted(done),'open_compulsory_cases':sorted(ro-done),'full_mask_zlib_base64':base64.b64encode(zlib.compress(bits,9)).decode()}
    dst.write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(json.dumps({k:v for k,v in result.items() if k in ('new_cells','current_cells','mask_sha256','additional_long_families')}))
if __name__=='__main__':main()
