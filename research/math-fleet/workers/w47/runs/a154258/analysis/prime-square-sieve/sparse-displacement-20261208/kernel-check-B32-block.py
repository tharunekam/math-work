"""Compile one complete immutable block of second-shell primality proofs under official Lean."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import time

def digest(data):
    return hashlib.sha256(data).hexdigest()

def chunks(whole, record):
    original = whole.read_bytes()
    if digest(original) != record['sha256'] or len(original) != record['bytes']:
        raise ValueError('generated source differs from its archived exact bytes')
    source = original.decode('utf-8')
    pieces = re.split(r'(?m)(?=^namespace A154258\.)', source)
    header, bodies = pieces[0], pieces[1:]
    if len(bodies) != record['links']+2 or ''.join(pieces) != source:
        raise ValueError('unrecognized source boundaries')
    prefix=whole.stem.removesuffix('Checked')
    steps = []
    for k,body in enumerate(bodies):
        ns=prefix+'Pratt' if k==0 else prefix
        if not body.startswith('namespace A154258.'+ns+'\n') or body.rstrip().splitlines()[-1] != 'end A154258.'+ns:
            raise ValueError('unexpected namespace')
        if k>=2 and f'theorem step{k-1:03d} : Nat.Prime ' not in body:
            raise ValueError('unexpected step')
        if k>0 and steps and len(steps[-1])+len(body)<=180_000:
            steps[-1]+=body
        else:
            steps.append(body)
    if ''.join(steps)!=''.join(bodies):raise ValueError('lost declaration bytes')
    result=[]
    for k,body in enumerate(steps):
        name=f'{prefix}Part{k:02d}'
        dependency='' if k==0 else 'import '+result[k-1][0]+'\n'
        result.append((name,dependency+header+body))
    return result

def git(path,*args):
    return subprocess.check_output(['git','-C',str(path),*args],text=True).strip()

def save(path,record):
    path.write_bytes((json.dumps(record,indent=2)+'\n').encode())

def check(formal, result, command, file, name):
    start=time.monotonic()
    proc=subprocess.run(command,cwd=formal,capture_output=True,timeout=4800)
    receipt={'module':name,'source_sha256':digest(file.read_bytes()),'command':list(map(str,command)),
             'cwd':str(formal),'exit':proc.returncode,'stdout':proc.stdout.decode('utf-8',errors='replace'),
             'stderr':proc.stderr.decode('utf-8',errors='replace'),'seconds':time.monotonic()-start}
    save(result/(name+'.json'),receipt)
    if proc.returncode!=0: raise RuntimeError(name+'\n'+receipt['stdout']+'\n'+receipt['stderr'])
    return receipt

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--split-only',nargs=2,metavar=('DIRECTORY','DIGEST_TABLE'))
    parser.add_argument('--block',type=int)
    args=parser.parse_args()
    if args.split_only:
        directory,table=map(Path,args.split_only)
        entries=json.loads(table.read_bytes())
        total=0
        for row in entries:
            whole=directory/f"Shell32Prime{row['index']:04d}Checked.lean"
            total+=len(chunks(whole,row))
        print(json.dumps({'roots':len(entries),'checked_chunk_partitions':total,'raw_bytes':sum(r['bytes'] for r in entries)}))
        return
    assert args.block is not None and 0<=args.block<90
    k=args.block
    root=Path.cwd();proofs=root/'proofs';formal=root/'formal';result=root/'result'
    result.mkdir(exist_ok=True); generated=root/'generated';generated.mkdir(exist_ok=True)
    spec=json.loads(Path(__file__).with_name('whole-B32-native-spec.json').read_bytes())
    repo_dir=spec['directory']; src=proofs/repo_dir
    assert git(proofs,'rev-parse','HEAD')==spec['inputs']
    for path,sha in spec['pins'].items():
        assert git(proofs,'rev-parse','HEAD:'+path)==sha
    assert git(formal,'rev-parse','HEAD')==spec['formal']
    manifest=src/'whole-B32-pratt/manifest.json'
    subprocess.run(['node',str(src/'generate-whole-B32-primes.js'),str(manifest),
                    str(src/'whole-shell-B32-local-pari'),str(k),str(k),str(generated)],check=True)
    expected=(src/'whole-B32-lean-source-receipts'/f'generated-{k:03d}.json').read_bytes()
    assert (generated/f'generated-{k:03d}.json').read_bytes()==expected
    entries=json.loads(expected)
    loader=root/'native-loader'/spec['loader']
    assert git(root/'native-loader','hash-object',str(loader))==spec['loader_blob']
    api=runpy.run_path(str(loader))
    api['TEMP'].mkdir(exist_ok=True);lean=api['toolchain']()
    os.environ['PATH']=str(lean.parent)+os.pathsep+os.environ['PATH']
    lake=lean.parent/'lake.exe'
    version=subprocess.check_output([lean,'--version'],text=True).strip()
    assert '4.33.1' in version and spec['lean_revision'] in version
    with (result/'cache.log').open('wb') as out:
        subprocess.run([lake,'exe','cache','get'],cwd=formal,stdout=out,stderr=subprocess.STDOUT,check=True)
    packages={o['name']:o['rev'] for o in json.loads((formal/'lake-manifest.json').read_bytes())['packages'] if o['type']=='git'}
    for pkg,ref in packages.items():assert git(formal/'.lake/packages'/pkg,'rev-parse','HEAD')==ref
    assert packages['mathlib']==spec['mathlib']
    provenance={'lean':version,'formal':spec['formal'],'packages':packages,'input_commit':spec['inputs'],
          'block':k,'github_run':os.environ['GITHUB_RUN_ID'],'job':os.environ['GITHUB_JOB']}
    save(result/'platform.json',provenance)
    obj=formal/'.lake/build/lib/lean';obj.mkdir(parents=True,exist_ok=True)
    cmd=[str(lake),'env','lean','-DwarningAsError=true']
    def build(name,file):
        path=formal/(name+'.lean');shutil.copyfile(file,path)
        rec=check(formal,result,cmd+['-o',str(obj/(name+'.olean')),path.name],path,name)
        assert (obj/(name+'.olean')).is_file()
        return rec
    for name in ['KernelPratt','ElementaryEC','ElementaryECReplay']:
        build(name,src/'whole-B32-shell-lean'/(name+'.lean'))
    certificates=[]
    for row in entries:
        key=f"Shell32Prime{row['index']:04d}"
        whole=generated/(key+'Checked.lean')
        parts=chunks(whole,row);module_hashes=[]
        for name,part in parts:
            file=generated/(name+'.lean');file.write_bytes(part.encode())
            module_hashes.append(build(name,file)['source_sha256'])
        decl=row['declaration'];last=parts[-1][0];name=key+'Audit'
        file=formal/(name+'.lean')
        file.write_bytes((f'import {last}\nexample : Nat.Prime {row["prime"]} := {decl}\n#print axioms {decl}\n').encode())
        verified=check(formal,result,cmd+[file.name],file,name)
        axioms=api['axioms'](verified['stdout']+'\n'+verified['stderr'],decl)
        receipt={**row,'compiled_parts':module_hashes,'audit_source_sha256':verified['source_sha256'],'axioms':axioms,'exit':0}
        save(result/(key+'-certified.json'),receipt)
        print(key,decl,'kernel accepted',len(parts),'modules',flush=True)
        certificates.append(receipt)
    save(result/f'complete-{k:03d}.json',{'provenance':provenance,'certificates':certificates,'exit':0})
if __name__=='__main__':main()
