"""Verify all 95 compact proof objects, restore them for Lean, and link the original upstream H1."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
from zipfile import ZipFile

import compact_cases as cases
import compact_root_source as source
import review_compact as audit

REPO='tharunekam/math-work'
RUN=47452725007
HEAD='6006fcd58795d88195b78a5a250b13cc94f01d48'
AXIOMS="'W40CompactHybrid.solution' depends on axioms: [propext, Classical.choice, Quot.sound]"
MODULES=['Reflection','Certificate','Selected61','HybridCover','CoverLeaf','CoverInputs','CompactRoot','CompactCanonical']


def api(path, stream=None):
    if stream is not None:
        subprocess.run(['gh','api',path],stdout=stream,check=True)
        return None
    return json.loads(subprocess.check_output(['gh','api',path]))


def inventory():
    r=api(f'repos/{REPO}/actions/runs/{RUN}')
    if r['head_sha']!=HEAD or r['status']!='completed' or r['conclusion']!='success':
        raise RuntimeError(f'95-case run {RUN} is {r["status"]}/{r["conclusion"]} at {r["head_sha"]}')
    out={};page=1
    while True:
        items=api(f'repos/{REPO}/actions/runs/{RUN}/artifacts?per_page=100&page={page}')['artifacts']
        for item in items:
            if item['name'] in out:raise ValueError('Duplicate artifact '+item['name'])
            out[item['name']]=item
        if len(items)<100:return out
        page+=1


def get_artifact(item,tmp):
    z=tmp/(str(item['id'])+'.zip')
    with z.open('wb') as stream:api(f'repos/{REPO}/actions/artifacts/{item["id"]}/zip',stream)
    with ZipFile(z) as archive:audit.verify_archive(archive,item,z)
    return z


def canonical_descriptor():
    return json.loads((cases.RESEARCH/'reflection/hosted-canonical/github-artifact.json').read_bytes())


def unpack_canonical(archive,stage,pin):
    expected=pin['member_sha256']
    if set(archive.namelist())!=set(expected):
        raise ValueError('Canonical ZIP members differ from the pinned manifest')
    for name,digest in expected.items():
        raw=archive.read(name)
        if audit.hash_bytes(raw)!=digest:
            raise ValueError(name+' differs from the pinned manifest')
        if name.startswith('canonical/'):
            target=stage/name
            if not target.resolve().is_relative_to((stage/'canonical').resolve()):
                raise ValueError('Unexpected canonical path')
            target.parent.mkdir(parents=True,exist_ok=True)
            target.write_bytes(raw)
    verify_canonical(stage)


def verify_canonical(stage):
    pin=canonical_descriptor()
    for name,digest in pin['member_sha256'].items():
        if name.startswith('canonical/') and audit.file_hash(stage/name)!=digest:
            raise ValueError('Restored canonical member differs: '+name)
    receipt=json.loads((stage/'canonical/prerequisite-receipt.json').read_bytes())
    if len(receipt['sources'])!=6 or cases.COMPILER not in receipt['toolchain']:
        raise ValueError('Canonical upstream prerequisite list differs')
    for row in receipt['sources']:
        relative='canonical/'+str(Path(row['module']).with_suffix('.olean'))
        if row['exit_code']!=0 or pin['member_sha256'][relative]!=row['olean_sha256']:
            raise ValueError('Canonical prerequisite was not compiled successfully: '+relative)
    return receipt


def restore_canonical(stage,tmp):
    pin=canonical_descriptor()
    item=api(f'repos/{REPO}/actions/artifacts/{pin["artifact_id"]}')
    if (item['id']!=pin['artifact_id'] or item['digest']!='sha256:'+pin['artifact_sha256']
        or item['size_in_bytes']!=pin['archive_bytes'] or item['workflow_run']['id']!=pin['run']
        or item['workflow_run']['head_sha']!=pin['head_sha']):
        raise ValueError('Published canonical prerequisite artifact differs')
    archive=get_artifact(item,tmp)
    with ZipFile(archive) as z:unpack_canonical(z,stage,pin)
    archive.unlink()
    return {key:pin[key] for key in ['run','head_sha','artifact_id','artifact_sha256','archive_bytes']}


def verify_source_checkouts(upstream,fc,receipt):
    def git(repo,*args):
        return subprocess.check_output(['git','-C',repo,*args],text=True).strip()
    for repo,key in [(upstream,'upstream_checkout'),(fc,'formal_conjectures'),(fc/'.lake/packages/mathlib','mathlib')]:
        if git(repo,'rev-parse','HEAD')!=receipt[key]:
            raise ValueError('Incorrect '+key+' checkout')
    for row in receipt['sources']:
        repo=upstream if row['source'].startswith('reductions/') else fc
        if (git(repo,'rev-parse','HEAD:'+row['source'])!=row['git_blob']
            or audit.file_hash(repo/row['source'])!=row['source_sha256']):
            raise ValueError('Upstream source or tree blob differs: '+row['source'])


def root_pins():
    pins=json.loads((cases.HERE/'compact-root-inputs.json').read_bytes())
    for name,digest in pins.items():
        if audit.file_hash(cases.RESEARCH/name)!=digest:
            raise ValueError('Root input changed: '+name)


def restore(stage,plain):
    items=inventory()
    report=stage/'report';modules=stage/'modules';mount=stage/'objects'
    for d in [report,modules,mount]:d.mkdir(parents=True,exist_ok=True)
    summary={'run_id':RUN,'revision':HEAD,'objects':{},'uncompressed_bytes':0}
    image=stage/'compact-objects.squashfs'
    if not plain and image.exists():raise ValueError('Use a fresh stage for a new sparse image')
    with tempfile.TemporaryDirectory(dir=stage) as work:
        tmp=Path(work)
        summary['canonical']=restore_canonical(stage,tmp)
        base=items['w40-compact-base']
        base_file=get_artifact(base,tmp)
        with ZipFile(base_file) as z:
            summary['base']=audit.base(z,base,report)
            for name,_ in cases.MODULES:
                (modules/(name+'.olean')).write_bytes(z.read('modules/'+name+'.olean'))
        base_file.unlink()
        root_index=items['w40-compact-95-index-'+HEAD]
        final_file=get_artifact(root_index,tmp)
        with ZipFile(final_file) as z:
            final=z.read('verified-cases.json')
            (report/'verified-cases.json').write_bytes(final)
        final_file.unlink()
        final=json.loads(final)
        independent=json.loads((cases.HERE/f'compact-run-{RUN}'/'verified-complete.json').read_bytes())
        if (independent['artifact_id']!=root_index['id'] or independent['artifact_sha256']!=root_index['digest'].removeprefix('sha256:')
            or independent['index_sha256']!=audit.file_hash(report/'verified-cases.json') or independent['verified_count']!=95):
            raise ValueError('Independent run receipt disagrees with the newly fetched final index')
        summary['final_index']={'artifact_id':root_index['id'],'artifact_sha256':root_index['digest'],'index_sha256':independent['index_sha256']}
        if (set(final['cases'])!=set(cases.selected()) or final['revision']!=HEAD
            or final['base_sha256']!=audit.file_hash(report/'base.json')):raise ValueError('Final index does not match the authenticated base')
        for node in cases.selected():
            src_info=items['w40-compact-'+node];obj_info=items['w40-compact-object-'+node]
            src=get_artifact(src_info,tmp)
            with ZipFile(src) as z:
                case=audit.case(z,src_info,report,node);receipt=audit.read_json(z,'receipt.json')
                if (final['cases'][node]['receipt_sha256']!=case['receipt_sha256']
                    or final['cases'][node]['source_sha256']!=case['source_sha256']
                    or final['cases'][node]['olean_sha256']!=case['olean_sha256']):raise ValueError(node+' final index')
                expected={receipt['module']+'.olean':receipt['olean_sha256']}
                for part in receipt.get('components',[]):
                    expected['W40Compact'+part['node']+'.olean']=part['olean_sha256']
            src.unlink()
            obj=get_artifact(obj_info,tmp);folder=tmp/'one';folder.mkdir()
            with ZipFile(obj) as z:
                if set(z.namelist())!=set(expected):raise ValueError(node+' object manifest differs')
                for filename,digest in expected.items():
                    if '/' in filename or not filename.startswith('W40Compactn'):raise ValueError(filename)
                    dst=folder/filename
                    with z.open(filename) as inp,dst.open('wb') as out:shutil.copyfileobj(inp,out)
                    if audit.file_hash(dst)!=digest:raise ValueError(filename+' object hash differs')
                    summary['uncompressed_bytes']+=dst.stat().st_size
            obj.unlink()
            if plain:
                for f in folder.iterdir():
                    target=mount/f.name
                    if target.exists():raise ValueError('Repeated object '+f.name)
                    f.replace(target)
            else:
                opts=['-no-progress','-processors','2','-comp','zstd']
                if not image.exists():opts+=['-noappend']
                subprocess.run(['mksquashfs',str(folder),str(image),*opts],check=True,stdout=subprocess.DEVNULL)
            shutil.rmtree(folder)
            summary['objects'][node]={'source_artifact':src_info['id'],'source_sha256':src_info['digest'],
                                       'object_artifact':obj_info['id'],'archive_sha256':obj_info['digest'],'object_count':len(expected)}
            cases.dump(report/'restore.json',summary)
            print('Verified',node,'objects',len(expected),flush=True)
    if not plain:
        summary['squashfs_bytes']=image.stat().st_size
        subprocess.run(['sudo','mount','-t','squashfs','-o','loop,ro',str(image),str(mount)],check=True)
        cases.dump(report/'restore.json',summary)


def link(stage,fc,upstream,local_lean,local_paths):
    lib=stage/'link';report=stage/'report';canonical=stage/'canonical'
    for d in [lib,report,canonical]:d.mkdir(parents=True,exist_ok=True)
    if local_lean:
        lean=str(local_lean.resolve());paths=local_paths.split(os.pathsep)
    else:
        lean=subprocess.check_output(['elan','which','lean'],cwd=fc,text=True).strip()
        raw=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=fc,text=True).strip()
        paths=[str((fc/path).resolve()) for path in raw.split(os.pathsep) if path]
    version=cases.version(lean)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[lib,stage/'modules',stage/'objects',canonical,*paths])))
    prerequisites=verify_canonical(stage)
    if not local_lean:verify_source_checkouts(upstream,fc,prerequisites)
    if version!=prerequisites['toolchain']:raise ValueError('Compiler differs from the original prerequisite objects')
    source.render(lib)
    subprocess.run([sys.executable,cases.RESEARCH/'clustered/cover_inputs.py',lib/'CoverInputs.lean'],check=True)
    result={'run_id':RUN,'case_revision':HEAD,'canonical_module':source.CANON,'statement':source.TARGET,
            'leaf_count':95,'reflected_pairs':61,'official_single_file_checker':False,'lean_version':version,'modules':[]}
    for name in MODULES:
        cmd=[lean,*cases.FLAGS,'-o',name+'.olean',name+'.lean'];start=time.monotonic()
        r=subprocess.run(cmd,cwd=lib,env=env,text=True,capture_output=True)
        rec={'module':name,'command':cmd,'exit_code':r.returncode,'stdout':r.stdout,'stderr':r.stderr,
             'source_sha256':audit.file_hash(lib/(name+'.lean')),'elapsed_seconds':round(time.monotonic()-start,3)}
        if not r.returncode:rec['olean_sha256']=audit.file_hash(lib/(name+'.olean'))
        result['modules'].append(rec);cases.dump(report/'compact-root-receipt.json',result)
        cases.ensure_clean(rec)
        shutil.copyfile(lib/(name+'.lean'),report/(name+'.lean'))
    if result['modules'][-1]['stdout'].strip()!=AXIOMS:raise ValueError('Exact canonical solution was not audited as expected')
    shutil.copyfile(lib/'CompactCanonical.olean',report/'CompactCanonical.olean')
    print(AXIOMS,flush=True)


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('mode',choices=['restore','link'])
    p.add_argument('stage',type=Path);p.add_argument('--plain',action='store_true')
    p.add_argument('--formal',type=Path);p.add_argument('--upstream',type=Path)
    p.add_argument('--lean',type=Path);p.add_argument('--extra-lean-path',default='')
    a=p.parse_args();cases.verify_pins();root_pins();stage=a.stage.resolve();stage.mkdir(parents=True,exist_ok=True)
    if a.mode=='restore':restore(stage,a.plain)
    else:link(stage,a.formal.resolve() if a.formal else None,a.upstream.resolve() if a.upstream else None,a.lean,a.extra_lean_path)


if __name__=='__main__':main()
