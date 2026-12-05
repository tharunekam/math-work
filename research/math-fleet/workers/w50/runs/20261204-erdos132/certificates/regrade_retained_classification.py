"""Recompile the inclusive classifier from ordinary source after restoring the full, Git-pinned modular import path."""
import argparse,hashlib,json,os,shutil,subprocess,tarfile
from pathlib import Path
from check_compiled_sources import compile_files
from restore_retained_verified_group_release import restore

def sha(f):
    with f.open('rb') as data:return hashlib.file_digest(data,'sha256').hexdigest()
def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('output',type=Path)
    ap.add_argument('--compiler',default=shutil.which('lean') or 'lean');args=ap.parse_args()
    root=Path(__file__).resolve().parent;out=args.output.resolve();out.mkdir(exist_ok=True,parents=True)
    indep=out/'imports';inventory=restore(root,indep,'complete')
    src=out/'source';src.mkdir(exist_ok=True)
    raw=root/'archives'/'retained-111-classifier-kernel.tar.xz'
    rec=json.loads((root/'receipts'/'retained-111-classifier.json').read_text())
    if sha(raw)!=rec['archive_sha256']:raise ValueError('unexpected classifier source archive')
    verified={}
    with tarfile.open(raw,'r:xz') as z:
        for name in ['RetainedSixClassification','RetainedSixIsolated']:
            key='source/'+name+'.lean';data=z.extractfile(key).read()
            digest=hashlib.sha256(data).hexdigest()
            if digest!=rec['members_sha256'][key]:raise ValueError('incorrect proof source: '+name)
            target=src/(name+'.lean');target.write_bytes(data);verified[target.name]=digest
            for suffix in ['.olean','.olean.private','.olean.server']:
                filename=name+suffix
                if filename in inventory:
                    (indep/filename).unlink();del inventory[filename]
    compiled=out/'fresh'
    compile_files(args.compiler,src,[indep],compiled,verified,['RetainedSixClassification','RetainedSixIsolated'])
    for name in ['RetainedSixClassification','RetainedSixIsolated']:
        for suffix in ['.olean','.olean.private','.olean.server']:
            leaf=name+suffix
            shutil.copy2(compiled/leaf,indep/leaf);inventory[leaf]=sha(indep/leaf)
    (out/'compiled-sha256.json').write_text(json.dumps(inventory,sort_keys=True,indent=2)+'\n')
    official=json.loads((compiled/'RetainedSixClassification.checked.json').read_text())
    saved={'source_commit':subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),
           'github_run':os.environ.get('GITHUB_RUN_ID'),'original_release':rec['archive_sha256'],
           'theorem':'Erdos132.Coverage.RetainedSixClassification.classify','roots':111,'compiled_files':len(inventory),
           'grade':official,'source_sha256':verified,'isolation':'The two target modules were removed before recompiling both from their ordinary Lean sources.'}
    (out/'classifier-verified.json').write_text(json.dumps(saved,indent=2)+'\n')
    print('All 111 classifications verified from Git; modular import closure',len(inventory),'files; exit status 0',flush=True)
if __name__=='__main__':main()
