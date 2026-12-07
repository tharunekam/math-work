#!/usr/bin/env python3
"""Direct sequential native replay for the source-preserving split (no Lake setup).
Reuses only rehashed objects bound to the four passing canonical receipts.
"""
import argparse, hashlib, importlib.util, json, os, pathlib, subprocess, sys
P=pathlib.Path
sha=lambda b:hashlib.sha256(b).hexdigest()
# Per-file SHA256 after immutable Git readback at c30beec1c7454717f8437a8743e4f19d05e8ea5c.
BASELINE_RECEIPTS = {
    "FoldRefutation": "cf951831c65c9ec2fa6fa7555c7fead43ce98adeaf02a38f449d5d9f4db40391",
    "NonfoldData": "2d5bec37141e50a33c70338ebb9a0cff6e1021a71592f7944fbe011072cb1c72",
    "NineteenFaceWitness": "7ffd6e54c3fd8f74ad3f9cd25abc55d00aa6c65b3c15a93cfed7568ce20fbd7e",
    "NineteenCoverData": "347c35fe6f5d646fea19a39e46185d818e337b0ea6e6fe96d660e79f694b889c"
}
def jread(p): return json.loads(p.read_bytes())
def jwrite(p,x): p.write_text(json.dumps(x,indent=2)+'\n')
def main():
    ap=argparse.ArgumentParser()
    for name in ['staging','evidence','lean','baseline','out']:
        ap.add_argument('--'+name,type=P,required=True)
    ap.add_argument('--pilot',action='store_true',help='Only the defs, rows0, column0 and column21')
    opt=ap.parse_args()
    stage,repo,lean,baseline,out=map(P.resolve,[opt.staging,opt.evidence,opt.lean,opt.baseline,opt.out])
    checker=repo/'research/math-fleet/workers/w868/ci/hosted_modules.py'
    assert sha(checker.read_bytes())=='ccfee6e7c9ccfed2c37da20487c1228dd72d0dd37d0e7c9d02fe648d3c0efa06'
    sp=importlib.util.spec_from_file_location('strict',checker)
    h=importlib.util.module_from_spec(sp);sp.loader.exec_module(h)
    version=subprocess.check_output([lean,'--version'],text=True).strip()
    actual=subprocess.check_output([lean,'--githash'],text=True).strip()
    assert '4.33.1' in version and actual==h.COMPILER_COMMIT
    manifest=stage/('pilot-manifest.json' if opt.pilot else 'full-manifest.json')
    items=h.load_sources(jread(manifest),manifest,repo)
    out.mkdir(parents=True,exist_ok=True);objects=out/'objects';(objects/'W868Draft').mkdir(parents=True,exist_ok=True)
    env=os.environ.copy();env.pop('LEAN_SRC_PATH',None);env['LEAN_PATH']=str(objects)
    known={};failed=[]; reports={}
    def fingerprint(stem):
        ans={}
        for ext in ['.olean','.olean.private','.olean.server','.ir']:
            if (p:=P(str(stem)+ext)).is_file():
                buf=p.read_bytes();ans[ext]={'bytes':len(buf),'sha256':sha(buf)}
        return ans
    for row in items:
        mod=row['module']; short=mod.split('.')[-1]; stem=objects/'W868Draft'/short
        if 'repository_path' in row:
            raw=baseline/(short+'.json')
            assert sha(raw.read_bytes())==BASELINE_RECEIPTS[short], 'Baseline receipt differs from archived native replay'
            rec=jread(raw)
            assert rec['module']==mod and rec['passed'] and rec['source']['sha256']==row['sha256']
            assert rec['compiler_commit']==actual and sha((baseline/(short+'.stdout')).read_bytes())==rec['stdout_sha256']
            assert h.audit_stdout((baseline/(short+'.stdout')).read_text(),row['expected_declarations'])[1]==[]
            prev=baseline/'objects'/'W868Draft'/short
            assert fingerprint(prev)==rec['compiled_artifacts'] and '.olean' in rec['compiled_artifacts']
            for ext in rec['compiled_artifacts']:
                link=P(str(stem)+ext);src=P(str(prev)+ext)
                if link.is_symlink(): assert link.resolve()==src
                else: assert not link.exists();link.symlink_to(src)
            known[mod]=rec['compiled_artifacts'];continue
        custom=[m for m in row['imports'] if m.startswith('W868Draft.')]
        if any(m not in known for m in custom):
            failed.append(mod+' (blocked by import)');continue
        sourcepath=row['resolved_source_path']; source_sha=sha(sourcepath.read_bytes());assert source_sha==row['sha256']
        # A past success is reusable only for identical source, compiler, imported artifacts,
        # exact printed axioms, output files and flags.
        path=out/(short+'.json');stdout=out/(short+'.stdout')
        agrees={m:known[m] for m in custom}
        cmd=[str(lean),*h.LEAN_FLAGS,'-o',str(P(str(stem)+'.olean')),str(sourcepath.relative_to(stage))]
        if path.is_file() and stdout.is_file():
            old=jread(path)
            if (old['passed'] and old['source_sha256']==source_sha and old['compiler_commit']==actual
                    and old['command']==cmd and old['dependencies']==agrees and old['compiled_artifacts']==fingerprint(stem)
                    and sha(stdout.read_bytes())==old['stdout_sha256'] and not h.audit_stdout(stdout.read_text(),row['expected_declarations'])[1]):
                print('REUSE',mod,flush=True);known[mod]=old['compiled_artifacts'];reports[mod]=old['axioms'];continue
        for ext in ['.olean','.olean.private','.olean.server','.ir']:
            p=P(str(stem)+ext)
            if p.exists(): p.unlink()
        print('BEGIN',mod,flush=True);ex=h.run_command(cmd,stage,env,stdout)
        ax,bad=h.audit_stdout(stdout.read_text(),row['expected_declarations'])
        if ex['exit_code']!=0: bad.append('nonzero compiler exit')
        art=fingerprint(stem)
        if '.olean' not in art: bad.append('no compiled object')
        rr={'module':mod,'source_sha256':source_sha,'compiler_commit':actual,'compiler_version':version,'checker_sha256':sha(checker.read_bytes()),
            'execution':ex,'command':cmd,'lean_path':str(objects),'dependencies':agrees,'compiled_artifacts':art,
            'stdout_sha256':sha(stdout.read_bytes()),'axioms':ax,'expected_declarations':row['expected_declarations'],'failures':bad,'passed':not bad}
        jwrite(path,rr)
        print('END',mod,'FAIL' if bad else 'PASS',flush=True)
        if bad: failed.append(mod)
        else: known[mod]=art;reports[mod]=ax
    summary={'mode':'pilot' if opt.pilot else 'full','manifest_sha256':sha(manifest.read_bytes()),'compiler_commit':actual,
             'dependency_and_generated_passes':list(known),'generated_axioms':reports,'failed':failed,'passed':not failed}
    jwrite(out/('pilot-summary.json' if opt.pilot else 'full-summary.json'),summary)
    return int(bool(failed))
if __name__=='__main__': sys.exit(main())
