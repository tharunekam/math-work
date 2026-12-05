"""Recover and grade the traditional private import closure from the fully Git-backed classifier."""
import argparse,hashlib,json,os,re,shutil,subprocess,sys,tempfile
from pathlib import Path
from zipfile import ZipFile
from check_compiled_sources import compile_files
from restore_retained_verified_group_release import BANDS,OBJECT,load_packet,restore
from bootstrap_retained_classification import main as regrade_public

def sha(f):
    with f.open('rb') as data:return hashlib.file_digest(data,'sha256').hexdigest()

def private(src,out,first,last):
    release=json.loads((src/'kept-six-binding-release.json').read_text())
    spec=next(m for m in release['numeric'] if m['first']<=first<=last<=m['last'])
    pub=out/'base';restore(src,pub,'base')
    folder=out/'numeric';folder.mkdir(exist_ok=True);proofs=out/'private';proofs.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        name=f"retained-{spec['first']}-{spec['last']}-original.zip"
        original=load_packet(src/'archives',name,spec['digest'],Path(tmp))
        with ZipFile(original) as z:
            files={}
            for p in z.namelist():
                n=Path(p).name
                if n=='sources.json' or OBJECT.fullmatch(n) or re.fullmatch(r'[A-Z][A-Za-z0-9]*\.lean',n):
                    if n in files:raise ValueError('duplicate numerical source or object '+n)
                    files[n]=p
            for n,p in files.items():(folder/n).write_bytes(z.read(p))
    subprocess.run([sys.executable,str(src/'restore_private_numerical.py'),str(first),str(last),str(folder),str(pub),str(proofs)],check=True)
    rec=json.loads((proofs/f'private-{first}-{last}-closure.json').read_text())
    if any(sha(proofs/n)!=h for n,h in rec['sha256'].items()):raise ValueError('private artifact inventory differs')
    print(len(rec['modules']),'original private implementation modules verified for roots',first,'to',last,flush=True)

def join(src,out,shards,compiler):
    original=sys.argv
    try:
        sys.argv=[original[0],str(out),'--compiler',compiler];regrade_public()
    finally:sys.argv=original
    imports=out/'imports';seen=set();sources={};shard_meta=[]
    audit=out/'private-receipts';audit.mkdir(exist_ok=True)
    for marker in sorted(shards.rglob('private-*-closure.json')):
        data=json.loads(marker.read_text());roots=set(range(data['first'],data['last']+1))
        if seen & roots:raise ValueError('overlapping parent ranges')
        seen|=roots;shard_meta.append({'first':data['first'],'last':data['last'],'modules':len(data['modules']),'receipt_sha256':sha(marker)})
        shutil.copy2(marker,audit/marker.name)
        for n,h in data['sha256'].items():
            f=marker.parent/n
            if sha(f)!=h:raise ValueError('private producer hash mismatch: '+n)
            if OBJECT.fullmatch(n):dest=imports/n
            elif n.endswith(('.checked.json','.log')):dest=audit/n
            else:raise ValueError('unexpected private receipt member '+n)
            if dest.exists() and sha(dest)!=h:raise ValueError('divergent private input: '+n)
            if not dest.exists():shutil.copy2(f,dest)
        for module in data['modules']:
            receipt=json.loads((marker.parent/(module+'.checked.json')).read_bytes())
            if receipt['exit'] or not receipt['audit'].startswith('Axiom audit passed') or 'sorryAx' in receipt['stdout']:
                raise ValueError('unclean private module '+module)
            sources[module+'.lean']=receipt['source_sha256']
    if seen!=set(range(5359,5470)):raise ValueError('incomplete traditional arithmetic closure')
    modular=out/'source'/'RetainedSixIsolated.lean';probe=out/'traditional';probe.mkdir(exist_ok=True)
    name='GitTraditionalRetained';f=probe/(name+'.lean')
    header='module\npublic import RetainedSixClassification\npublic section\n'
    original_source=modular.read_text()
    if not original_source.startswith(header):raise ValueError('unexpected audit source header')
    f.write_text(original_source.replace(header,'import RetainedSixClassification\n',1).replace('RetainedSixIsolated',name))
    compile_files(compiler,probe,[imports],probe,{f.name:sha(f)},[name])
    objects={p.name:sha(p) for p in sorted(imports.iterdir()) if OBJECT.fullmatch(p.name)}
    result={'statement':'Erdos132.Coverage.RetainedSixClassification.classify','source_commit':subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),
            'github_run':os.environ.get('GITHUB_RUN_ID'),'private_source_sha256':sources,'numeric_private_shards':shard_meta,
            'private_grade':json.loads((probe/(name+'.checked.json')).read_bytes()),'import_sha256':objects}
    (out/'traditional-release.json').write_text(json.dumps(result,indent=2)+'\n')
    print(len(sources),'replayed private modules and',len(objects),'archived Lean object facets; legacy import passed, exit status 0',flush=True)

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('mode',choices=['private','join']);p.add_argument('work',type=Path)
    p.add_argument('--first',type=int);p.add_argument('--last',type=int);p.add_argument('--shards',type=Path);p.add_argument('--compiler',default=shutil.which('lean') or 'lean')
    args=p.parse_args();src=Path(__file__).resolve().parent;w=args.work.resolve();w.mkdir(exist_ok=True,parents=True)
    if args.mode=='private':private(src,w,args.first,args.last)
    else:join(src,w,args.shards,args.compiler)
if __name__=='__main__':main()
