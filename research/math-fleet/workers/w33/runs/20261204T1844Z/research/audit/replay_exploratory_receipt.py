#!/usr/bin/env python3
"""Verify a w33 exploratory Lean receipt without modifying any artifact file.

Supply the request SHA, workflow head SHA and run ID from the pinned packet
and GitHub run. The workflow ZIP digest is checked when extracting the archive;
this read-only replay checks its manifest and the compiler records within it.
It emits an independent JSON record to stdout. No file in the manifest is
opened for writing. A successful replay is not official checker acceptance.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re


def need(value, message):
    if not value:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def replay(folder, run_id, head, request_hash):
    base = folder.resolve()
    def read(name):
        q = Path(name)
        need(not q.is_absolute() and '..' not in q.parts, 'unsafe receipt name')
        path = base / q
        need(path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(base), 'bad receipt file: '+name)
        return path.read_bytes()
    def js(name):
        return json.loads(read(name))
    manifest = {}
    for line in read('SHA256SUMS').decode().splitlines():
        h, sep, name = line.partition('  ')
        need(sep and re.fullmatch('[0-9a-f]{64}',h) and name not in manifest, 'ambiguous checksum row')
        need(sha(read(name)) == h, 'raw checksum differs: '+name)
        manifest[name] = h
    def raw(name):
        need(name in manifest,'unchecked raw member: '+name)
        return read(name)
    def obj(name):
        return json.loads(raw(name))
    need(manifest.get('request.json') == request_hash, 'not the external pinned request')
    q,r = obj('request.json'),obj('result.json')
    need(q['mode'] == r['mode'] == 'explore' and q['require_axiom_audit'] is True,'not mandatory exploratory audits')
    need(r['official_checked'] is False and r['github_sha'] == r['evidence_commit'] == head and str(r['github_run_id']) == str(run_id),'wrong workflow identity')
    need(r['checker_commit']==q['checker_commit'] and r['formal_commit']==q['formal_commit'],'pin mismatch')
    rt = obj('runtime-before.json'); need(rt==obj('runtime-after.json'),'runtime changed')
    need(rt['formal_commit']==q['formal_commit'] and rt['lean_toolchain']==q['lean_toolchain'] and rt['manifest_sha256']==q['lake_manifest_sha256'] and rt['packages']['mathlib']==q['mathlib_commit'],'wrong runtime')
    version=raw('lean-version.stdout.log').decode().strip();need(version==r['lean_version'] and q['lean_compiler_commit'] in version,'wrong Lean build')
    codes, sources = r['compile_exit_codes'],q['sources'];need(len(codes)==len(sources),'missing compile result')
    need(r['status']==('exploratory_compile_passed' if all(c==0 for c in codes) else 'exploratory_compile_failed'),'status mismatch')
    allowed={'propext','Classical.choice','Quot.sound'};seen=set();items=[];results=[];traces=[]
    for i,(spec,code) in enumerate(zip(sources,codes)):
        name=f'FleetExplore_{i}.lean';stem=f'explore-{i}';source=raw(spec['path']);need(sha(source)==spec['sha256'],'wrong source hash')
        inv=obj(stem+'.invocation.json');need(inv['argv']==['lake','env','lean','--json',name] and inv['exit_code']==code,'bad invocation')
        audited=raw('audited-'+name).decode();prefix=source.decode().rstrip()+'\n';need(audited.startswith(prefix),'compiled source prefix differs')
        commands=audited[len(prefix):].splitlines();targets=spec['axiom_targets'];need(targets and len(set(targets))==len(targets) and len(commands)==2*len(targets),'bad audit suffix')
        messages=[]
        for line in raw(stem+'.stdout.log').decode().splitlines():
            if not line:continue
            try: m=json.loads(line)
            except ValueError:continue
            if isinstance(m,dict):messages.append(m)
        levels=Counter(m.get('severity') for m in messages)
        if code==0:need(not inv['timed_out'] and not levels['error'],'successful file has error/timeout')
        for j,decl in enumerate(targets):
            mark=re.fullmatch(r'#print "(FLEET_AUDIT_[0-9a-f]{32})"',commands[2*j]);need(mark and commands[2*j+1]=='#print axioms _root_.'+decl,'requested declaration order differs')
            nonce=mark[1];need(nonce not in seen,'duplicate nonce');seen.add(nonce)
            if code!=0:continue
            at=prefix.count('\n')+1+2*j
            def info(lineno):
                match=[m for m in messages if m.get('severity')=='information' and m.get('fileName')==name and not m.get('caption') and m.get('pos')=={'line':lineno,'column':0}];need(len(match)==1,'ambiguous report: '+decl);return match[0]['data'].rstrip()
            need(info(at)==nonce,'wrong nonce: '+decl);report=info(at+1)
            if report==f"'{decl}' does not depend on any axioms": aset=set()
            else:
                a=re.fullmatch(re.escape("'"+decl+"' depends on axioms: ")+r'\[([^\]]*)\]',report,re.S);need(a,'invalid report: '+decl);aset={v.strip() for v in a[1].split(',') if v.strip()}
            need(aset<=allowed,'unapproved axioms: '+decl);items.append({'declaration':decl,'file':name,'axioms':sorted(aset),'report':report});traces.append({'file':name,'declaration':decl,'nonce':nonce,'marker_line':at,'report_line':at+1,'column':0,'axioms':sorted(aset)})
        results.append({'path':spec['path'],'sha256':spec['sha256'],'compile_exit_code':code,'accepted_target_count':len(targets) if code==0 else 0,'warnings':levels['warning'],'errors':levels['error']})
    need(items==r['axiom_audits']==obj('research-axiom-audits.json'),'original audit record mismatch')
    return {'replay':'PASS','official_checked':False,'run_id':str(run_id),'head_sha':head,'request_sha256':request_hash,'verified_raw_checksums':len(manifest),'sources':results,'accepted_reports':len(items),'accepted_distinct_declarations':len({a['declaration'] for a in items}),'location_audits':traces}


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('folder',type=Path);ap.add_argument('--run-id',required=True);ap.add_argument('--head',required=True);ap.add_argument('--request-sha256',required=True);a=ap.parse_args();print(json.dumps(replay(a.folder,a.run_id,a.head,a.request_sha256),indent=2))
