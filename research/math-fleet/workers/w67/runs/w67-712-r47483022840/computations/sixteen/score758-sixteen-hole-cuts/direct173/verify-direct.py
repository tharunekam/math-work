"""Reproduce the E173,H<=16 directed extension from the independently enumerated old row roster."""
import gzip,hashlib,json,os,subprocess
from pathlib import Path
R=Path(__file__).resolve().parent
def main():
    files=[('e173-ordinary.txt.gz','directional-parents.txt','3333cad3d265a1a255a8a27e605c917a9f629663ddb3de54975ed415f047328d'),
           ('e173.rows.tsv.gz','directional-rows.tsv','486360ea76197b1f91ffdc63004eca0f342510ae7ff84eb95c5858b7b4918dd9')]
    for zipped,out,sha in files:
        raw=gzip.decompress((R/zipped).read_bytes());assert hashlib.sha256(raw).hexdigest()==sha
        (R/out).write_bytes(raw)
    words=(R/'directional-parents.txt').read_text().splitlines()
    rs=[tuple(map(int,l.split()))for l in (R/'directional-rows.tsv').read_text().splitlines()]
    assert len(words)==1461 and len(rs)==10266 and len(set(rs))==len(rs) and {r[0]for r in rs}==set(range(len(words)))
    cc=os.getenv('CXX','c++');subprocess.run([cc,'-std=c++20','-O3',str(R/'direct.cpp'),'-o',str(R/'direct')],check=True)
    p=subprocess.run([str(R/'direct'),str(R/'directional-parents.txt'),str(R/'directional-rows.tsv'),str(R/'directional-children.txt')],capture_output=True,check=True)
    assert p.stdout==(R/'direct173.log').read_bytes() and p.stderr==b'' and not (R/'directional-children.txt').read_bytes()
    print(p.stdout.decode().strip())
if __name__=='__main__':main()
