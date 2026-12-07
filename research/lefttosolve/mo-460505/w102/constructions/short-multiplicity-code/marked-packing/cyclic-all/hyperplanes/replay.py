"""Compile two independent exact hyperplane catalogues and certify the 729-flat moment."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

classes=[1,7,8,12,14]
sets=[[66752,50016,20336,4864,496,32,16,0,0,0,0],
      [65488,52096,18944,4672,912,64,0,0,0,0,0],
      [66000,50912,20192,4256,560,64,0,0,0,0,0],
      [66400,48800,21008,4352,848,32,0,0,0,0,0],
      [65840,51552,19680,4768,688,0,0,0,0,0,0]]
def main():
    ap=argparse.ArgumentParser();ap.add_argument('catalogue',type=Path);a=ap.parse_args()
    src=Path(__file__).resolve().parent;raw=a.catalogue.read_bytes()
    if hashlib.sha256(raw).hexdigest()!='fdcf4ce70ccde2eaa55e0394d65f9606bfd8e18f0acf7693f90ad4394f2d9b0a':
        raise ValueError('unexpected cyclic classification')
    data=json.loads(raw)
    with tempfile.TemporaryDirectory() as folder:
        work=Path(folder)
        for f in ['enumerate','independent-halves']:
            subprocess.run(['g++','-std=c++17','-O3',str(src/(f+'.cpp')),'-o',str(work/f)],check=True)
        for k,expected in zip(classes,sets):
            rows=data['classes'][k]['full_bases']+[data['forced_short_orbit_base']]
            inp=' '.join(str(x) for row in rows for x in row)+'\n'
            forward=subprocess.run([work/'enumerate'],input=inp,stdout=subprocess.DEVNULL,stderr=subprocess.PIPE,text=True,check=True)
            direct=[int(v.split('/')[0]) for v in forward.stderr.split()[2:]]
            backward=subprocess.run([work/'independent-halves'],input=inp,capture_output=True,text=True,check=True)
            assert direct==list(map(int,backward.stdout.split()))==expected
            upper=sum(4*count*(n-8)*(n-13) for n,count in zip(range(8,19),expected) if n>=14)
            moment=32*243+32*31*81-21*32*243+104*729
            assert moment==648 and upper<moment
            print(json.dumps({'class':k,'possible_sets_n8_to_n18':expected,'maximum_positive_contribution':upper,'necessary_sum':moment}),flush=True)
if __name__=='__main__':main()
