"""Rebuild the signed, physical six-maximum frontier from its earlier universal roots."""
from pathlib import Path
from hashlib import sha256
import json, shutil, subprocess, sys, tempfile
import numpy as np
ROOT=Path(__file__).resolve().parent
def run(*cmd):
    return subprocess.run(cmd,check=True,capture_output=True,text=True).stdout
def lines(path):
    return [list(map(int,s.split())) for s in Path(path).read_text().splitlines()]
def write(path,rows):
    Path(path).write_text(''.join(' '.join(map(str,r))+'\n' for r in rows))
def main():
    import os
    with tempfile.TemporaryDirectory() as work:
        os.chdir(work)
        cpp=('positive-quotients','negative-domains','recover-defect-two','negative-final','complete-double-hosts')
        py=('orthogonal-negatives','canonical-positives','prepare-defect-two','quotient-boards')
        for s in (*[name+'.py' for name in py],'layouts.json','surviving-positives.txt'):
            shutil.copyfile(ROOT/s,s)
        for name in cpp:run('c++','-std=c++17','-O2',str(ROOT/(name+'.cpp')),'-o',name)
        cases=json.loads(Path('layouts.json').read_text())
        write('blocks',([len(b),*b]for L in cases[:8]for b in L['blocks']))
        write('positives',(v for v in lines('surviving-positives.txt')if v[0]<8))
        print(run('./positive-quotients','blocks','positives','positive-gram-frontier.txt'),end='',flush=True)
        print(run('./negative-domains','blocks','positive-gram-frontier.txt','negative-domains.txt'),end='',flush=True)
        print(run(sys.executable,'canonical-positives.py'),end='',flush=True)
        reps=set(lines('representative-ids.txt')[0])
        assert len(reps)==44
        for rank in (7,6):
            print(run(sys.executable,'orthogonal-negatives.py',str(rank)),end='',flush=True)
        assert not lines('negative-factor-7.txt')
        run(sys.executable,'prepare-defect-two.py')
        print(run('./recover-defect-two','defect-two-input.tsv','five'),end='',flush=True)
        positives=lines('positive-gram-frontier.txt')
        five=[row[:3]+positives[row[0]][4:]+row[3:]for row in lines('five')]
        six=[row for row in lines('negative-factor-6.txt')if row[0] in reps]
        assert (len(five),len(six))==(18,312)
        for name,rows in [('five',five),('six',six)]:
            for _,_,_,*physical in rows:
                A=np.array([[(v//3**j)%3 for j in range(7)]for v in physical])
                assert np.all((A[:13].T@A[:13]-A[13:].T@A[13:])%3==0)
            write(name+'-rows',rows)
            print(run('./negative-final','blocks',name+'-rows',name+'-final'),end='',flush=True)
        assert not lines('five-final')
        assert Path('six-final').read_bytes()==(ROOT/'final-rank-six.txt').read_bytes()
        receipt=run('./complete-double-hosts','blocks','six-final','complete-double-cores.tsv')
        assert receipt==(ROOT/'complete-double-cores.log').read_text()
        assert sha256(Path('complete-double-cores.tsv').read_bytes()).hexdigest()=='252c75471c2f4d07b28d7c1f48cb21a3b85634d63b99feef3f342cecb09fd026'
        print(run(sys.executable,'quotient-boards.py'),end='',flush=True)
        classes=json.loads(Path('board-orbits.json').read_text())
        assert (len(classes),sum(row['orbit_size'] for row in classes))==(5792,19052)
        assert sha256(Path('board-orbits.json').read_bytes()).hexdigest()=='2a86472cb1aa5a0daa6d8dfcc3df0f8a72fb04c38b27c92c350b686384332a4b'
        print('PASS: 19 signed inputs; 19,052 physical boards; 5,792 projective orbits.')
if __name__=='__main__':main()
