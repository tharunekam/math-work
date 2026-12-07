"""Rebuild the finite positive-core, negative-covariance and projective orbit censuses."""
import json,os,shutil,subprocess,sys,tempfile
from collections import Counter
from pathlib import Path
source=Path(__file__).resolve().parent
def run(cmd,cwd,output=None):
    stdout=subprocess.run(cmd,cwd=cwd,capture_output=True,text=True,check=True).stdout
    if output:(cwd/output).write_text(stdout)
    return stdout
with tempfile.TemporaryDirectory(prefix="w102-multineg-") as root:
    tmp=Path(root)
    os.environ['OPENBLAS_NUM_THREADS']='1'
    exe=tmp/'positive-core'
    run(['c++','-O3','-std=c++17',str(source/'positive-core.cpp'),'-o',str(exe)],tmp)
    for family,maximum in [('eight-lights',5),('seven-lights',6)]:
        dest=tmp/family;dest.mkdir()
        for p in (source/family).iterdir():
            if p.suffix in ('.py','.cpp'):shutil.copyfile(p,dest/p.name)
        run([sys.executable,'layout.py'],dest)
        run([str(exe),'five-max-284-sign-input.txt',str(maximum),'surviving-positives.txt'],dest,'positive-core.log')
        for name in ('positive-core.log','surviving-positives.txt'):
            assert (dest/name).read_bytes()==(source/family/name).read_bytes()
    a=tmp/'eight-lights'
    with (a/'known-blocks.tsv').open('w') as out:
        for row in json.loads((a/'layouts.json').read_bytes()):
            for block in row['positive_pairs']:print(len(block),*block,file=out)
    for target in ('positive-quotients','partial-hosts'):
        run(['c++','-O3','-std=c++17',target+'.cpp','-o',target],a)
    run(['./positive-quotients','known-blocks.tsv','surviving-positives.txt','positive-gram-frontier.txt'],a,'positive-gram-frontier.log')
    assert (a/'positive-gram-frontier.log').read_bytes()==(source/'eight-lights'/'positive-gram-frontier.log').read_bytes()
    log=run([sys.executable,'recover-negative.py','positive-gram-frontier.txt','signed.txt'],a)
    assert "'decomposed': 126" in log and "'cap': 54" in log
    run(['./partial-hosts','known-blocks.tsv','signed.txt','exact-partials.txt'],a)
    assert len((a/'exact-partials.txt').read_text().splitlines())==12
    run([sys.executable,'fill-spares.py'],a)
    assert len(json.loads((a/'complete-double-hosts.json').read_bytes()))==58
    run([sys.executable,'quotient-physical-cores.py'],a)
    orbits=json.loads((a/'physical-core-orbits.json').read_bytes())
    assert Counter(map(len,orbits))=={2:15,4:7}
    assert sorted(i for orbit in orbits for i in orbit)==list(range(58))
    detail=run([sys.executable,'seven-negative.py'],tmp/'seven-lights')
    assert '(3, 0): 480' in detail and '(4, 0): 232' in detail
    print('Five maxima: 14 shapes, 42 Gram arrays, 12 signed cores, 58 ten-host fillings, 22 projective classes.')
    print('Six maxima: all triple-bearing layouts excluded; five of eight no-triple shapes remain.')
