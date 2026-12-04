"""Rebuild the 26-site extension from its audited 24/25-site prerequisites."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
BASE=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(argv,out):
    with out.open('wb') as stream:subprocess.run(argv,cwd=BASE,check=True,stdout=stream)
def same(local,name):
    if sha(local)!=sha(BASE/name):raise SystemExit(f'{name} mismatch: {sha(local)}')
    print(f'{name} {sha(local)}')
def main():
    with TemporaryDirectory() as d:
        t=Path(d)
        for name in ['nine_subresidue_profiles','nine_hex_components','nine_equilateral']:
            out=t/(name+'.json')
            run([sys.executable,str(BASE/(name+'.py'))],out)
            same(out,out.name)
        name='nine_isosceles_pairs.jsonl';out=t/name
        run([sys.executable,str(BASE/'nine_isosceles_pairs.py')],out);same(out,name)
        roots=t/'nine_isosceles_roots.txt'
        roots.write_text(''.join(json.loads(z)['word']+'\n' for z in out.read_text().splitlines()))
        same(roots,roots.name)
        for src in ['nine_isosceles_glue','nine_isosceles_cubics']:
            subprocess.run(['c++','-std=c++17','-O2',str(BASE/(src+'.cpp')),'-o',str(t/src)],check=True)
        triples=t/'triples'
        run([str(t/'nine_isosceles_glue'),str(roots),str(triples)],t/'nine_isosceles_glue.txt')
        same(t/'nine_isosceles_glue.txt','nine_isosceles_glue.txt')
        if sha(triples)!='178a04ede407d61b14b4070e61894558c267b47096f1399bd26ed96cc3a62f8d':raise SystemExit('triple generation mismatch')
        print('45,955 rooted triples '+sha(triples))
        last=t/'nine_isosceles_last_words.txt'
        run([str(t/'nine_isosceles_cubics'),str(triples),str(last)],t/'nine_isosceles_cubics.txt')
        same(t/'nine_isosceles_cubics.txt','nine_isosceles_cubics.txt');same(last,last.name)
        out=t/'nine_isosceles_final.jsonl'
        run([sys.executable,str(BASE/'nine_isosceles_final.py'),str(last)],out);same(out,out.name)
        j=[json.loads(z) for z in out.read_text().splitlines()]
        assert len(j)==132 and sum('unit' in a for a in j)==128
        assert all(a.get('unit') or (a.get('basis')==['x + 1','y - 2'] and a['finite']==[{'ratios':['-1','2'],'sites':[]}]) for a in j)
        print('PASS. K=Q(sqrt(-3)), n=26 and n=27 only beyond the prior checkpoints.')
if __name__=='__main__':main()
