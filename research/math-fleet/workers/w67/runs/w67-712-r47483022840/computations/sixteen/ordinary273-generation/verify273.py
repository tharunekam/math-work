"""Rebuild all fifteen-point 273-edge types and independently check the 78-arc threshold."""
import gzip,hashlib,json,os,subprocess,sys
from pathlib import Path
R=Path(__file__).resolve().parent
def run(argv,**kw):return subprocess.run(argv,cwd=R,check=True,capture_output=True,**kw)
def main():
    for cc,flags,src,out in [('CC',['-std=c11'],['enumerate.c','emit.c'],'enumerate'),('CC',['-std=c11'],['arc-filter.c'],'arc-filter'),('CXX',['-std=c++17'],['unique.cpp'],'unique')]:
        run([os.getenv(cc,'cc' if cc=='CC' else 'c++'),*flags,'-O3',*src,'-o',out])
    old=gzip.decompress((R/'ordinary219.txt.gz').read_bytes())
    assert hashlib.sha256(old).hexdigest()=='d1f4d0716f0197c0eef3e3d341afa32edb072789a7112f8ad6edc1242c50143d'
    (R/'ordinary219.txt').write_bytes(old)
    first=run([sys.executable,'children220.py','--edges','273']).stdout
    assert first==(R/'children220-273.jsonl').read_bytes()
    (R/'children220.jsonl').write_bytes(first)
    second=run([sys.executable,'children219.py','273']).stdout
    assert second==(R/'273via219.jsonl').read_bytes()
    for which in ('273via220','273via219'):
        result=json.loads(run([sys.executable,'normalize.py',which]).stdout)
        assert result==json.loads((R/('norm'+which+'.json')).read_bytes())
    combined=run([str(R/'unique'),'15'],input=(R/'273via220.txt').read_bytes()+(R/'273via219.txt').read_bytes())
    assert combined.stderr==(R/'ordinary273-count.txt').read_bytes()
    assert combined.stdout==gzip.decompress((R/'ordinary273.txt.gz').read_bytes())
    result=run([str(R/'arc-filter'),'15','78'],input=combined.stdout)
    assert result.stderr==(R/'arc78-ordinary273.log').read_bytes() and result.stdout==b''
    print(combined.stderr.decode().strip())
    print(result.stderr.decode().strip())
if __name__=='__main__':main()
