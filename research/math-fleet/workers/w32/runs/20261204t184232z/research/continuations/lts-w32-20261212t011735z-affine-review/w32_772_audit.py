"""Independent audit of actual downloaded research-only checker archive.
Usage: python w32_772_audit.py w32-772-checker.zip
"""
import collections, hashlib, json, re, sys, zipfile
from pathlib import Path

def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()

def audit(path):
    raw=Path(path).read_bytes()
    assert sha(raw)=='212262a886f382fe08e513e0dbcaa09fcc441e542d2088cc43bb99f38c63d5e5'
    with zipfile.ZipFile(path) as z:
        assert z.testzip() is None
        m=json.loads(z.read('manifest.json')); r=json.loads(z.read('research-receipt.json'))
        source=z.read('Erdos661Helpers.lean'); audit=z.read('Erdos661HelpersAudit.lean')
        assert sha(source)==m['source_sha256']==r['source_sha256']
        assert sha(audit)==r['audit_sha256']
        assert blob(source)=='df428de70eae5c5deefd9cab24222c59021749ce'
        assert blob(z.read('manifest.json'))=='66c1a1f3aca0daeb09da6769ab061528e12863e9'
        assert blob(z.read('research-receipt.json'))=='f832c4635051dc552c7fa734f8abf17111880fd7'
        assert r['declarations']==m['declarations'] and len(set(m['declarations']))==772
        names=m['declarations']; messages=[json.loads(x) for x in z.read('lean-messages.jsonl').splitlines()]
        counts=collections.Counter(x['severity'] for x in messages)
        assert counts=={'information':1544}
        actual={}
        for i,name in enumerate(names):
            check=messages[2*i]['data']; msg=messages[2*i+1]['data']
            assert check.startswith(name+' ') or check.startswith(name+':') or check.startswith(name+'.{') or check.startswith(name+'\n'), (name,check)
            if msg==f"'{name}' does not depend on any axioms": ax=[]
            else:
                match=re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]",msg,re.S)
                assert match and match.group(1)==name, (name,msg)
                ax=match.group(2).replace("\n", "").split(', ') if match.group(2) else []
            assert set(ax)<= {'propext','Classical.choice','Quot.sound'}
            actual[name]=ax
        assert actual==r['axioms']
        assert audit.startswith(source.rstrip()+b'\n')
        tail=audit[len(source.rstrip()):].decode().splitlines()
        assert [x.split('_root_.',1)[1] for x in tail if x.startswith('#check _root_.')]==names
        assert [x.split('_root_.',1)[1] for x in tail if x.startswith('#print axioms _root_.')]==names
        assert z.read('lean-stderr.log')==b''
        assert z.read('lean.exit').strip()==z.read('research.exit').strip()==b'0'
        assert r['success'] and r['kernel_compile_success'] and r['axioms_allowed']
        assert not r['full_root_accepted'] and not r['official_tools_check_sh_run']
        assert r['compiler_rc']==r['research_rc']==r['stderr_bytes']==0 and r['problems']==[]
        assert z.read('evidence-commit.txt').decode().strip()==r['evidence_commit']=='c241114cc8b21d100724081b5859e1bd75cfabb0'
        assert blob(z.read('pinned-source.lean'))=='a0c0574f653fee800a3e32dbaa2edc9f081519bf'
        assert sha(z.read('lake-manifest.json'))==r['lake_manifest_sha256']=='c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9'
        pins=dict(line.split('\t') for line in z.read('package-pins.tsv').decode().splitlines())
        assert pins['mathlib']==r['mathlib_commit']=='0df444a360eaa60ab8c11dca51a86af692955474'
        assert r['formal_commit']=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
        assert '4.33.1' in r['lean_version'] and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in r['lean_version']
        return dict(research_only=True,run=48910753747,job=150425192896,artifact=16588789387,zip_sha256=sha(raw),zip_crc=True,zip_entries=len(z.namelist()),source_sha256=sha(source),source_blob=blob(source),receipt_sha256=sha(z.read('research-receipt.json')),receipt_blob=blob(z.read('research-receipt.json')),manifest_sha256=sha(z.read('manifest.json')),manifest_blob=blob(z.read('manifest.json')),messages_sha256=sha(z.read('lean-messages.jsonl')),audit_sha256=sha(audit),declarations=len(names),axiom_entries=len(actual),axiom_free=sum(not a for a in actual.values()),actual_diagnostics=dict(counts),compiler_rc=0,research_rc=0,stderr_bytes=0,formal_commit=r['formal_commit'],mathlib_commit=r['mathlib_commit'],lean_version=r['lean_version'],full_root_accepted=False,official_tools_check_sh_run=False)

if __name__=='__main__': print(json.dumps(audit(sys.argv[1]),indent=2))
