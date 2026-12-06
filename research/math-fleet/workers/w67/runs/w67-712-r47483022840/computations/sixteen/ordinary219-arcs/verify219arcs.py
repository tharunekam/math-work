"""Recompute the attainable 14-colour arc thresholds on the entire size-219 census."""
import gzip,hashlib,os,subprocess
from pathlib import Path
R=Path(__file__).resolve().parent
def main():
    data=gzip.decompress((R/'ordinary219.txt.gz').read_bytes())
    assert hashlib.sha256(data).hexdigest()=='d1f4d0716f0197c0eef3e3d341afa32edb072789a7112f8ad6edc1242c50143d'
    subprocess.run([os.getenv('CC','cc'),'-std=c11','-O3',str(R/'arc-filter.c'),'-o',str(R/'arc-filter')],check=True)
    for k,expected in [(67,b''),(66,gzip.decompress((R/'219-66.txt.gz').read_bytes()))]:
        run=subprocess.run([str(R/'arc-filter'),'14',str(k)],input=data,check=True,capture_output=True)
        assert run.stdout==expected and run.stderr==(R/f'219-{k}.log').read_bytes()
        print(run.stderr.decode().strip())
if __name__=='__main__':main()
