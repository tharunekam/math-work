"""Independently apply the unmodified upstream static gate to all physical sources in one verified archive."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse,hashlib,json,shutil,subprocess,sys,tarfile,tempfile

def main(packet,upstream,receipt,workers=2,temporary=None):
    packet=packet.resolve();upstream=upstream.resolve();manifest=json.loads((packet/'manifest.json').read_bytes());arc=packet/'sources.tar.xz'
    def digest(p):
        with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
    assert digest(arc)==manifest['sha256'] and manifest['region']==0
    target='Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H1.R1.H1.R1.H4'
    casefiles={a['file'] for a in manifest['physical_cases']};assert all(p.startswith(('reductions/'+target+'.','proofs/'+target+'.')) for p in casefiles)
    pin=subprocess.check_output(['git','-C',str(upstream),'rev-parse','HEAD']).decode().strip()
    with tempfile.TemporaryDirectory(dir=temporary,prefix='w113-lint-c00-') as temp:
        base=Path(temp);(base/'reductions').mkdir();(base/'proofs').mkdir()
        with tarfile.open(arc,'r:xz') as tar:
            assert tar.getnames()==manifest['paths'] and len(set(manifest['paths']))==len(manifest['paths'])
            for name in manifest['paths']:
                ent=tar.getmember(name);assert ent.isfile() and len(Path(name).parts)==2 and Path(name).parts[0] in ('proofs','reductions')
                raw=tar.extractfile(ent).read();assert hashlib.sha256(raw).hexdigest()==manifest['files'][name];(base/name).write_bytes(raw)
        for i in range(1,len(target.split('.'))+1):
            rel=Path('reductions')/('.'.join(target.split('.')[:i])+'.lean')
            if (upstream/rel).is_file() and not (base/rel).exists():shutil.copyfile(upstream/rel,base/rel)
        lint=upstream/'tools/lint.py';catalog=upstream/'data/catalog.json';cache=base/'long-tail-ids'
        def run(name):
            c=subprocess.run([sys.executable,'-I',str(lint),name,str(catalog),'--id-cache',str(cache)],cwd=base,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
            assert c.stdout,(name,c.returncode,c.stderr.decode()[:300]);d=json.loads(c.stdout)
            if not d['ok']:raise RuntimeError((name,d.get('errors')))
            return {'file':name,'type':d['type'],'ok':True}
        names=manifest['paths'];verified=[run(names[0])]
        with ThreadPoolExecutor(max_workers=workers) as pool:
            for i,ans in enumerate(pool.map(run,names[1:]),1):
                verified.append(ans)
                if i%40==0:print('upstream static gate',i,'of',len(names),flush=True)
    receipt.parent.mkdir(parents=True,exist_ok=True)
    result={'upstream_snapshot':pin,'upstream_linter_sha256':digest(lint),'public_archive_sha256':manifest['sha256'],'all_pass':True,'checked_files':len(verified),'physical_submissions':len(casefiles),'included_prerequisite_files':len(names)-len(casefiles),'proofs':sum(v['file'].startswith('proofs/') for v in verified),'reductions':sum(v['file'].startswith('reductions/') for v in verified),'verified_paths':verified}
    receipt.write_text(json.dumps(result,indent=2)+'\n');print('exact upstream static lint passed',len(verified),manifest['sha256'],flush=True)
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('packet',type=Path);a.add_argument('upstream',type=Path);a.add_argument('receipt',type=Path);a.add_argument('--workers',type=int,default=2);a.add_argument('--temporary',type=Path);main(**vars(a.parse_args()))
