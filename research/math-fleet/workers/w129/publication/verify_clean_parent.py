"""Read the unchanged stock verdict from the clean parent submission artifact."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from zipfile import ZipFile

BASE = 'ecd11c4acf562aceeae4a14a0a8af77ff66e0ecb'
HEAD = 'c59cbe1b5170a2d4cfdbdebbcd2b5991d538916b'
TREE = '957d280a4cd88630799563bcf27d8f92977b9552'
PACK = '6c9db999dcb55c9e7706ff0d51bbe96c11849009a20388d03f753a3494b0acaf'
SOURCE = '0621afd043fd6f8ac3e813e2d4addb671aade1eda1cc4060d814240ff0a3ec64'
TARGET = 'Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H4'
FILE = 'reductions/' + TARGET + '.R1.lean'
LEAN = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'

def verify(path, archive_sha, worker, run, artifact):
    if sha256(path.read_bytes()).hexdigest() != archive_sha:
        raise ValueError('artifact SHA256 differs from GitHub')
    with ZipFile(path) as z:
        if z.testzip() is not None: raise ValueError('corrupt checker ZIP')
        def read(p):return z.read(p).decode().strip()
        expected = {'selected':FILE, 'fork-head.txt':HEAD, 'submission-tree.txt':TREE,
                    'fork-diff.txt':'A\t'+FILE, 'submission-pack-sha256.txt':PACK}
        for p,want in expected.items():
            if read(p)!=want: raise ValueError('invalid '+p)
        rev = read('revisions.txt').splitlines()
        if rev != [BASE,'9097e2f90e66d2f6244209cb1c07f7120d17ec53',
                   '0df444a360eaa60ab8c11dca51a86af692955474',worker]:
            raise ValueError('wrong checker run provenance')
        version=read('lean-version.txt')
        if '4.33.1' not in version or LEAN not in version: raise ValueError('incorrect Lean')
        pre=Path(FILE).stem+'/'
        if read(pre+'source.sha256').split() != [SOURCE, 'canonical/'+FILE]:
            raise ValueError('wrong source')
        command=read(pre+'command.txt')
        if command != 'bash /repo/tools/check.sh '+FILE+' /out/verdict.json':
            raise ValueError('wrong official command')
        rc=int(read(pre+'checker.exit'))
        raw=z.read(pre+'verdict.json'); verdict=json.loads(raw)
        if (rc!=0 or not verdict.get('ok') or verdict.get('file')!=FILE or
            verdict.get('type')!='reduction' or verdict.get('verdict')!='accepted' or
            len(verdict.get('hypotheses',[]))!=2 or
            verdict.get('target')!='OMA.R_'+TARGET.rsplit('.',1)[0].replace('.','_')+'.H4' or
            verdict.get('theorem')!='OMA.R_'+(TARGET+'.R1').replace('.','_')+'.main' or
            'axioms within propext, Classical.choice, Quot.sound' not in verdict.get('reason','')):
            raise ValueError('the canonical checker did not accept this exact file')
        report={'git_commit':HEAD,'base_commit':BASE,'git_tree':TREE,'source_sha256':SOURCE,
                'verdict_sha256':sha256(raw).hexdigest(),'command':command,'exit_code':rc,
                'stdout':z.read(pre+'checker.log').decode(),'lean_version':version,
                'run':run,'worker_commit':worker,'artifact_id':artifact,'artifact_sha256':archive_sha}
    return raw, report

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('zip','archive_sha','worker_commit','run','artifact_id','dest'):
        p.add_argument(name)
    a=p.parse_args();raw,result=verify(Path(a.zip),a.archive_sha,a.worker_commit,int(a.run),int(a.artifact_id))
    dest=Path(a.dest);dest.mkdir(parents=True,exist_ok=True)
    (dest/'clean-verdict.json').write_bytes(raw)
    (dest/'clean-check.json').write_text(json.dumps(result,indent=2)+'\n')
    print('Canonical checker accepted the exact one-file commit',result['git_commit'])
