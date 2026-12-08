"""Recognize checked-in direct row proofs from the two fleet receipt formats."""
import hashlib
import json
from pathlib import Path
import re
import shutil
import tarfile


def digest(data):
    return hashlib.sha256(data).hexdigest()


def record(stdout, theorem):
    found=re.search(r"'"+re.escape(theorem)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",stdout)
    if found is None:
        return None
    return sorted(x.strip() for x in (found.group(1) or '').split(',') if x.strip())


def restore(row, search, folder, fingerprint, version, canonical):
    w=row['w']
    module='WitegRejectedRow'+str(w)
    theorem=f'WitegRow{w}.rejected'
    mode='sixHoles' if row['group'] else 'ordinary'
    binding=f'(WitegForest.searchMode {w} 53 .{mode}).unresolved = 0'
    for path in sorted(search.rglob(f'row-{w}-sources.tar.gz')):
        candidates=[path.with_name(f'row-{w}-receipt.json'),path.with_name('receipt.json')]
        for prior in candidates:
            if not prior.is_file():
                continue
            receipt=json.loads(prior.read_text())
            if receipt.get('source_archive')!=path.name or receipt.get('archive_sha256')!=digest(path.read_bytes()):
                continue
            if not (receipt.get('lean') == version or
                    receipt.get('lean')=='4.33.1' and receipt.get('lean_commit')=='819816b2e0a3bf405af45ae5c7af2491d8f5bee6'):
                continue
            if receipt.get('row',row)!=row or receipt.get('statement',binding)!=binding:
                continue
            commands=receipt.get('commands',[])
            if not commands or any(cmd.get('exit_code')!=0 for cmd in commands):
                continue
            audited=None
            replayed=False
            for cmd in commands:
                argv=cmd.get('argv') or cmd.get('command') or []
                stdout=cmd.get('stdout_and_stderr',cmd.get('stdout',''))
                if argv and Path(argv[0]).name=='lean' and argv[-1]==module+'.lean':
                    audited=record(stdout,theorem)
                if argv and Path(argv[0]).name=='leanchecker' and argv[-1]==module and 'replaying '+module in stdout:
                    replayed=True
            if audited is None or set(audited)-{'propext','Quot.sound','Classical.choice'} or not replayed:
                continue
            with tarfile.open(path) as tar:
                entries={m.name:m for m in tar.getmembers()}
                if not all(m.isfile() and Path(name).name==name for name,m in entries.items()):
                    raise ValueError('Invalid member in '+str(path))
                manifest=json.load(tar.extractfile('manifest.json'))
                order=manifest['order']; hashes=manifest['sha256']
                if (manifest.get('commit')!='819816b2e0a3bf405af45ae5c7af2491d8f5bee6' or
                    manifest.get('lean')!='4.33.1' or len(order)!=len(set(order)) or module not in order or
                    set(entries)!={'manifest.json',*(n+'.lean' for n in order)} or
                    hashes.keys()!={n+'.lean' for n in order}):
                    continue
                for name,expected in hashes.items():
                    raw=tar.extractfile(name).read()
                    if digest(raw)!=expected:
                        raise ValueError('Corrupt archived Lean source '+name)
                if any(name not in hashes or hashes[name]!=digest(canonical[name]) for name in
                       ['Lookup.lean','WitegTreeTraversal.lean','WitegTagConsume.lean','FinalForest.lean','WitegForest.lean']):
                    continue
                source=tar.extractfile(module+'.lean').read().decode()
                signature='theoremrejected:(searchMode'+str(w)+'53.'+mode+').unresolved=0:='
                if signature not in ''.join(source.split()):
                    continue
            folder.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(path,folder/'lean-sources.tar.gz')
            shutil.copyfile(prior,folder/'seed-receipt.json')
            log=folder/'commands.jsonl'
            log.write_text(''.join(json.dumps(c)+'\n' for c in commands))
            normalized=dict(status='verified',evidence_kind='checked-in',row=row,mode=mode,
                            binding=binding,declaration=theorem,axioms=audited,lean=version,inputs_sha256=fingerprint,
                            source_archive_sha256=receipt['archive_sha256'],commands_sha256=digest(log.read_bytes()),
                            seed_receipt_sha256=digest(prior.read_bytes()),seed_receipt_path=str(prior.relative_to(search)),
                            session=receipt.get('session_id',receipt.get('session')),research_commit=receipt.get('source_commit'))
            (folder/'verified.json').write_text(json.dumps(normalized,indent=2,sort_keys=True)+'\n')
            return True
    return False
