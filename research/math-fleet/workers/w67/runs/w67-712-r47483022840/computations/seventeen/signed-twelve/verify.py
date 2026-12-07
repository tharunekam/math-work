"""Rebuild the equality roster and exclude every order-twelve score of 126."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT=Path(__file__).resolve().parent


def run(args, **kwargs):
    return subprocess.run(args,capture_output=True,check=True,**kwargs)


def main():
    given={}
    for name in ["zip10.json.gz","zip11.json.gz","zip12.json.gz"]:
        with gzip.open(ROOT/name,"rt") as fp: given.update(json.load(fp))
    def seed(n,e): return "".join(w+"\n" for w in given[f"s{n}e{e}"]).encode()
    result={}
    with tempfile.TemporaryDirectory() as td:
        d=Path(td)
        for exe,src,compiler in [("enum",["enumerate-stream.c","emit-stream.c"],os.getenv("CC","cc")),
                                 ("joint",["joint-filter.c"],os.getenv("CC","cc")),
                                 ("unique",["unique.cpp"],os.getenv("CXX","c++"))]:
            run([compiler,"-O3","-std=c++17" if exe=="unique" else "-std=c11",
                 *[ROOT/f for f in src],"-o",d/exe])
        def cut(n,h,b):
            return run([d/"joint",str(n),"0",str(h)],input=b)
        def extend(n,e,h,b):
            p=d/"seeds";p.write_bytes(b)
            gen=subprocess.Popen([d/"enum",str(n),str(e),str(2**64-1),p,"-","-"],
                                 stdout=subprocess.PIPE,stderr=subprocess.PIPE)
            final=run([d/"joint",str(n+1),"0",str(h)],stdin=gen.stdout)
            gen.stdout.close();stats=gen.stderr.read();assert gen.wait()==0
            norm=run([d/"unique",str(n+1)],input=final.stdout)
            result[f"extend-{n+1}-{e}-{h}"]=[stats.decode().strip(),final.stderr.decode().strip(),
                                                 norm.stderr.decode().strip(),hashlib.sha256(final.stdout).hexdigest()]
            return norm.stdout
        ten=cut(10,4,seed(10,74)).stdout;assert ten.count(b"\n")==186
        assert not extend(10,99,4,ten)
        eleven=extend(10,100,5,ten)
        assert eleven==(ROOT/"E100-H5.txt").read_bytes() and eleven.count(b"\n")==67
        for e,h in [(131,5),(132,6)]:
            assert not extend(11,e,h,eleven)
        small=gzip.decompress((ROOT/"e133-h11.txt.gz").read_bytes())
        assert small.count(b"\n")==5054 and not cut(12,8,small).stdout
        for e,h in [(134,8),(135,9),(136,10)]:
            assert not cut(12,h,seed(12,e)).stdout
        result["additional_twelve_point_exclusions"]=[[133,8],[134,8],[135,9],[136,10]]
        result["E100-H5-roster-sha256"]=hashlib.sha256(eleven).hexdigest()
        bound=125;seq={"12":bound}
        for n in range(13,18):
            bound=n*bound//(n-3);seq[str(n)]=bound
        result["ordinary_minus_holes"]=seq
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    main()
