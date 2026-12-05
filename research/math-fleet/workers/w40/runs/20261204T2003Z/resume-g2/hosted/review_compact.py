"""Independently verify downloaded GitHub proof artifacts, their input pins, and all branch receipts."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
from zipfile import ZipFile

import compact_cases as compact


def hash_bytes(raw):
    return sha256(raw).hexdigest()


def file_hash(p):
    return hash_bytes(p.read_bytes())


def read_json(z,name):
    return json.loads(z.read(name))


def verify_archive(z,meta,source):
    if len(set(z.namelist()))!=len(z.namelist()):raise ValueError('Repeated ZIP member')
    if meta['digest']!='sha256:'+file_hash(source) or meta['size_in_bytes']!=source.stat().st_size:
        raise ValueError('GitHub ZIP digest or size mismatch')
    if meta['expired']:raise ValueError('GitHub artifact expired')


def base(z,meta,stage):
    d=read_json(z,'base.json')
    if d['revision']!=meta['workflow_run']['head_sha'] or d['nodes']!=compact.selected() or d['pins_sha256']!=file_hash(compact.PINS):
        raise ValueError('Base revision, 95-cell selection or input pins differ')
    if compact.COMPILER not in d['lean_version'] or len(d['modules'])!=len(compact.MODULES):raise ValueError('Compiler or modules differ')
    for module,f in compact.MODULES:
        rec=d['modules'][module];receipt=read_json(z,'modules/'+module+'.json')
        compact.ensure_clean(receipt)
        for suffix,key in [('lean','source_sha256'),('olean','olean_sha256'),('json','receipt_sha256')]:
            if hash_bytes(z.read('modules/'+module+'.'+suffix))!=rec[key]:raise ValueError(module+'.'+suffix)
        if rec['source_sha256']!=file_hash(compact.RESEARCH/f):raise ValueError(module+' source')
    cells={c['node']:c for c in json.loads((compact.RESEARCH/'clustered/manifest.json').read_bytes())['cases']}
    for k in d['nodes']:
        for filename,key in [('core.cnf','shared_core_sha256'),('stage6.tree','tree_sha256')]:
            if hash_bytes(z.read('inputs/'+k+'/'+filename))!=cells[k][key]:raise ValueError(k+' '+filename)
    (stage/'base.json').write_bytes(z.read('base.json'))
    return {'lean_version':d['lean_version'],'modules_verified':len(d['modules']),'input_pairs_verified':len(d['nodes'])}


def case(z,meta,stage,node):
    d=json.loads((stage/'base.json').read_bytes())
    c=next(c for c in json.loads((compact.RESEARCH/'clustered/manifest.json').read_bytes())['cases'] if c['node']==node)
    if node not in d['nodes']:raise ValueError(node)
    r=read_json(z,'receipt.json')
    def check(r,name,numeric,folder=''):
        compact.ensure_clean(r)
        module='W40Compact'+name
        if (r['node']!=name or r['module']!=module or r['revision']!=d['revision'] or r['lean_version']!=d['lean_version']
            or r['base_sha256']!=file_hash(stage/'base.json') or r['pins_sha256']!=d['pins_sha256']
            or r['source_sha256']!=hash_bytes(z.read(module+'.lean')) or r['axioms']!=compact.proved(r['stdout'],name,numeric)
            or r['schedule_sha256']!=hash_bytes(z.read(folder+'schedule.json'))):
            raise ValueError(name+' receipt does not match the archive or common base')
        if not re.fullmatch('[0-9a-f]{64}',r['olean_sha256']):raise ValueError('Missing compiled-object hash')
    components=r.get('components',[])
    check(r,node,not components)
    if r['core_sha256']!=c['shared_core_sha256'] or r['tree_sha256']!=c['tree_sha256']:raise ValueError(node+' original CNF or tree')
    seconds=r['elapsed_seconds']
    for part in components:
        name=part['node']
        if not re.fullmatch(node+'cr[10]*',name):raise ValueError(name)
        folder='parts/'+name+'/'
        rr=read_json(z,folder+'receipt.json');check(rr,name,True,folder)
        if (rr['source_sha256']!=part['source_sha256'] or rr['olean_sha256']!=part['olean_sha256']
            or hash_bytes(z.read(folder+'receipt.json'))!=part['receipt_sha256']):raise ValueError(name+' assembly metadata')
        ss=read_json(z,folder+'subcase.json')
        if ss['parent']!=node or ss['parent_tree_sha256']!=c['tree_sha256'] or ss['tree_sha256']!=rr['tree_sha256'] or ss['shared_core_sha256']!=rr['core_sha256']:
            raise ValueError(name+' subtree inputs')
        seconds+=rr['elapsed_seconds']
    return {'node':node,'component_count':len(components) or 1,'kernel_seconds':round(seconds,3),
            'coverage':'original cube geometric outcome','receipt_sha256':hash_bytes(z.read('receipt.json')),
            'source_sha256':r['source_sha256'],'olean_sha256':r['olean_sha256'],'axioms':r['axioms']}


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('input',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
    a.out.mkdir(parents=True,exist_ok=True);(a.out/'cases').mkdir(exist_ok=True)
    metas=json.loads((a.input/'metadata.json').read_bytes())
    metas=sorted(metas,key=lambda m:(m['name']!='w40-compact-base',m['name']))
    index_path=a.out/'index.json'
    idx=json.loads(index_path.read_bytes()) if index_path.is_file() else {'base':{},'verified_cases':{}}
    for m in metas:
        n=m['name'].removeprefix('w40-compact-')
        if n!='base' and not re.fullmatch('n[0-9]{5}',n):continue
        if n in idx['verified_cases']:continue
        src=a.input/(n+'.zip')
        if not src.is_file():continue
        with ZipFile(src) as z:
            verify_archive(z,m,src)
            if n=='base':
                row=base(z,m,a.out)
            else:
                if 'receipt.json' not in z.namelist() or read_json(z,'receipt.json').get('exit_code')!=0:
                    errors=[]
                    for filename in z.namelist():
                        if filename.endswith('.json'):
                            entry=read_json(z,filename)
                            if isinstance(entry,dict) and entry.get('exit_code',0)!=0:
                                errors.append({'module':entry.get('module'),'exit':entry['exit_code'],
                                               'stdout':str(entry.get('stdout',''))[-1600:],'stderr':str(entry.get('stderr',''))[-600:]})
                    idx.setdefault('incomplete_cases',{})[n]={'artifact_id':m['id'],'errors':errors}
                    failure=a.out/'incomplete';failure.mkdir(exist_ok=True)
                    shutil.copyfile(src,failure/(n+'.zip'))
                    continue
                row=case(z,m,a.out,n)
                idx.get('incomplete_cases',{}).pop(n,None)
        row.update(artifact_id=m['id'],artifact_sha256=m['digest'].removeprefix('sha256:'),size_bytes=m['size_in_bytes'])
        idx['run_id']=m['workflow_run']['id'];idx['revision']=m['workflow_run']['head_sha']
        if n=='base':idx['base']=row
        else:shutil.copyfile(src,a.out/'cases'/(n+'.zip'));idx['verified_cases'][n]=row
    idx['verified_count']=len(idx['verified_cases'])
    compact.dump(index_path,idx)
    print(idx['run_id'],idx['verified_count'],sorted(idx['verified_cases']))


if __name__=='__main__':main()
