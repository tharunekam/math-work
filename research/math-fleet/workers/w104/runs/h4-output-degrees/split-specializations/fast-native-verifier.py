"""Exact native evaluation of the same Frobenius operator used by the verifier."""
import ctypes, gzip, json, runpy, sys
from pathlib import Path
root=Path(__file__).resolve().parent
lib=ctypes.CDLL(sys.argv[1])
ptr=ctypes.c_void_p
lib.new_table.argtypes=[ptr,ctypes.c_size_t];lib.new_table.restype=ptr
lib.apply_table.argtypes=[ptr,ptr,ptr];lib.free_table.argtypes=[ptr]
v=runpy.run_path(str(root/'verify-negative-cores.py'))
raw=v['V']
def counts(p,wanted):
    assert raw['pgcd'](p,raw['derivative'](p))==1
    d=p.bit_length()-1
    n=8*((d+63)//64)
    f=(p^(1<<d)).to_bytes(n,'little')
    ctx=lib.new_table(f,d)
    if not ctx: raise MemoryError
    a=ctypes.create_string_buffer((2).to_bytes(n,'little'),n);b=ctypes.create_string_buffer(n)
    wanted_degrees={i for j in wanted for i in range(1,j+1) if j%i==0}
    exact={}
    try:
        for i in range(1,max(wanted_degrees)+1):
            lib.apply_table(ctx,a,b);a,b=b,a
            if i in wanted_degrees:
                z=int.from_bytes(a.raw,'little')
                k=raw['pgcd'](p,z^2).bit_length()-1
                k-=sum(value for j,value in exact.items() if i%j==0)
                assert k>=0 and k%i==0
                exact[i]=k
    finally:
        lib.free_table(ctx)
    return {i:exact[i]//i for i in wanted}
v['V']['degree_counts']=counts
file=Path(sys.argv[2])
opener=gzip.open if file.suffix=='.gz' else open
with opener(file, 'rt') as stream:
    rows=json.load(stream)
lo=int(sys.argv[3]) if len(sys.argv)>3 else 0
hi=int(sys.argv[4]) if len(sys.argv)>4 else max(r['s'] for r in rows)
for row in rows:
    if lo<=row['s']<=hi:
        print(*v['verify'](row),flush=True)
