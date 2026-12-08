"""Replay the bare suffix census in descending order or verify the archived rank files."""
from pathlib import Path
from hashlib import sha256
import argparse
import csv
import io
import json
import lzma
import re
import subprocess
import sys
import tempfile

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--from-rank',type=int,default=11,choices=(8,9,10,11))
    parser.add_argument('--through',type=int,default=8,choices=(8,9,10,11))
    parser.add_argument('--write',type=Path,help='Save completed rank files here as each rank finishes.')
    args=parser.parse_args()
    if args.through>args.from_rank:parser.error('Process ranks in descending order')
    here=Path(__file__).resolve().parent
    base=here.parent/'rank13'/'replay.cpp'
    assert sha256(base.read_bytes()).hexdigest()=='29038789cae3a7e429422ea2fc1b2964dd3d906a5b5f607314a11283340b29b1'
    source,=here.parent.parent.glob('Erdos142*.lean')
    source_bytes=source.read_bytes()
    assert sha256(source_bytes).hexdigest()=='9fe4bd786992761497d9c4525c518547b44e7f0f820813d0caec323cfc5f2fdd'
    line,=[v for v in source_bytes.decode().splitlines() if v.startswith('private def page (i')]
    pages=[int(x,16) for x in re.findall(r'0x([0-9a-fA-F]+)',line)]
    small=bytes((pages[n//128]>>(12*(n%128)))%16 for n in range(4096))
    assert sha256(small).hexdigest()=='b3c0ddf1cc8a35fbc32ecef13a9f91d365fde3b0910be4dcb3f533c864da9ce1'
    if args.write:args.write.mkdir(exist_ok=True,parents=True)
    totals={11:77559,10:194113,9:286147,8:274492}
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp);(work/'short-cap12.bin').write_bytes(small)
        subprocess.run([sys.executable,str(here/'rapid.py'),str(base),str(work/'rapid.cpp')],check=True)
        exe=work/'engine'
        subprocess.run(['c++','-std=c++20','-O3',str(work/'rapid.cpp'),'-o',str(exe)],check=True)
        for rank in range(args.from_rank,args.through-1,-1):
            raw=subprocess.check_output([str(exe),str(rank)],cwd=work)
            lines=raw.splitlines();previous=-1;yes=calls=0
            for line in lines:
                w,ok,n=map(int,line.split())
                assert w>previous and w.bit_count()==rank and ok in (0,1)
                assert all(not(w&(w>>d)&(w>>(2*d))&(w>>(3*d))) for d in range(1,8))
                previous=w;yes+=ok;calls+=n
            assert len(lines)==totals[rank]
            result={'rank':str(rank),'words':len(lines),'pass_count':yes,'calls':calls,'sha256':sha256(raw).hexdigest()}
            archive=here/f'bare-{rank}.tsv.xz'; meta=here/f'rank-{rank}.json'
            if archive.exists():assert lzma.decompress(archive.read_bytes())==raw and json.loads(meta.read_bytes())==result
            if args.write:
                (args.write/archive.name).write_bytes(lzma.compress(raw,preset=1))
                (args.write/meta.name).write_text(json.dumps(result,indent=2)+'\n')
            print(json.dumps(result),flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable Python assertions')
    main()
