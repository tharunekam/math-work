"""Independently replay the three bounds on large restrictions of E334/A90."""
import gzip,hashlib,os,subprocess,sys
from collections import Counter
from pathlib import Path
from read_inputs import inputs
R=Path(__file__).resolve().parent
def run(args,**kw):return subprocess.run(args,cwd=R,check=True,capture_output=True,**kw)
def main():
    run([sys.executable,'make-joint.py'])
    run([os.environ.get('CC','cc'),'-std=c11','-O3','joint-filter.c','-o','joint-filter'])
    families13=('\n'.join(inputs())+'\n').encode()
    families14=gzip.decompress((R/'ordinary219.txt.gz').read_bytes())+(R/'ordinary220.txt').read_bytes()
    families15=gzip.decompress((R/'ordinary273.txt.gz').read_bytes())+(R/'ordinary274.txt').read_bytes()+(R/'ordinary275.txt').read_bytes()
    for n,h,data,counts in [(13,14,families13,{}),(13,15,families13,{173:1461}),(13,16,families13,{173:1461}),(14,16,families14,{}),(15,16,families15,{})]:
        sol=run([str(R/'joint-filter'),str(n),'0',str(h)],input=data)
        words=sol.stdout.splitlines();assert Counter(w.count(b'1')for w in words)==counts
        if counts: assert hashlib.sha256(sol.stdout).hexdigest()=='3333cad3d265a1a255a8a27e605c917a9f629663ddb3de54975ed415f047328d'
        print(f'order={n} budget={h} {sol.stderr.decode().strip()}')
if __name__=='__main__':main()
