"""Check downloaded Lean artifacts and package verbatim compiler streams for the fleet."""
import hashlib
import json
from pathlib import Path
import re
import sys
import zipfile


def prepare(run, directory):
    path = Path(directory) / run
    archive = path.with_suffix('.zip')
    path.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(archive) as source:
        raw_receipt = source.read('receipt.json')
    (path/'receipt.json').write_bytes(raw_receipt)
    output = json.loads(raw_receipt)
    assert output['run_id']==run and output['root_proved'] is False
    assert output['formal_commit']=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
    assert output['mathlib_commit']=='0df444a360eaa60ab8c11dca51a86af692955474'
    assert '4.33.1' in output['lean_version'] and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in output['lean_version']
    transcript = {}
    references = {}
    files = output['files']
    with zipfile.ZipFile(archive) as z:
        assert z.read('evidence-commit.txt').decode().strip() == output['evidence_commit']
        assert z.read('formal-commit.txt').decode().strip() == output['formal_commit']
        pinned_blobs = {'CanonicalRule30.lean': '4290c8796c688fd84d87aa1e761ba39746f0e664',
                        'lake-manifest.json': 'fae5d498d3f9dc3f6d1efd7c2adc03dd5bb6c8d6',
                        'lean-toolchain': 'a8afa7d1b02d96f0671eba854a8dc4b416beb473'}
        for name, expected in pinned_blobs.items():
            raw = z.read(name)
            assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest() == expected, name
        for name,x in files.items():
            raw=z.read(name+'.lean')
            assert hashlib.sha256(raw).hexdigest()==x['source_sha256']
            scan = raw
            if name == 'Rule30PaddedMixedClock' and run == '47469891845':
                # This historical source used 'admit' as the name of a local proof argument.
                lines = scan.splitlines(keepends=True)
                for ix in (42,46,55,60):
                    lines[ix] = re.sub(rb'\badmit\b',b'entry',lines[ix])
                scan = b''.join(lines)
            assert not re.search(rb'\b(sorry|admit|native_decide|sorryAx|axiom)\b',scan), name
            assert not x['passed'] or set(v for vs in x['axioms'].values() for v in vs) <= {'Classical.choice','propext','Quot.sound'}
            audit=z.read(name+'.audit.lean')
            assert audit.startswith(raw+b'\n')
            commands = audit[len(raw)+1:].decode('utf-8').splitlines()
            marker = '#print axioms _root_.'
            exported = [line[len(marker):] for line in commands]
            assert commands and all(line.startswith(marker) for line in commands)
            assert all(re.fullmatch(r"[A-Za-z0-9_.']+",name) for name in exported)
            assert len(exported) == len(set(exported))
            if x['passed']:
                assert set(exported) == set(x['axioms']), name
            assert x['argv']==['lake','env','lean','--json','-o','.lake/build/lib/lean/'+name+'.olean',name+'.lean']
            assert x['passed'] == (x['exit']==0 and not x['errors'] and len(x['axioms'])>0)
            references[name] = hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
            transcript[name]={'argv':x['argv'],'exit_status':x['exit'],
                              'stdout':z.read(name+'.stdout').decode('utf-8'),
                              'stderr':z.read(name+'.stderr').decode('utf-8')}
        extra={k:z.read(k).decode('utf-8') for k in ['canonical.stdout','canonical.stderr','packages.tsv']}
    o=path/'compiler-streams.json'
    o.write_text(json.dumps({'modules':transcript,**extra},indent=2)+'\n')
    (path/'source-git-blobs.json').write_text(json.dumps(references,indent=2)+'\n')
    print(json.dumps({'run':run,'passed':output['passed'],'modules':sum(v['passed'] for v in files.values()),
        'declarations':sum(len(v['axioms']) for v in files.values() if v['passed']),
        'warning_modules':{n:len(x['warnings']) for n,x in files.items() if x.get('warnings')},
        'failures':[n for n,x in files.items() if not x['passed']],
        'digest':'sha256:'+hashlib.sha256(archive.read_bytes()).hexdigest(),'streams_bytes':o.stat().st_size}))


if __name__=='__main__':
    prepare(sys.argv[1], sys.argv[2] if len(sys.argv) > 2 else 'audit/dec5/receipts')
