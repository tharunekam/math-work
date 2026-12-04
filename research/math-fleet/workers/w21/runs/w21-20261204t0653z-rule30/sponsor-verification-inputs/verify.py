#!/usr/bin/env python3
"""Pinned sponsor-kit standalone verification; never a prize submission or OMA root check."""
import argparse,datetime,hashlib,json,os,re,resource,secrets,shutil,signal,subprocess,sys,time
from pathlib import Path
KIT='9cf48d591785a51168f591c763de379ae7bb22b6'
LEAN_COMMIT='eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
TAR_SHA='7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d'
PACKET='research/math-fleet/workers/w21/runs/w21-20261204t0653z-rule30/sponsor-verification-inputs'
WORKFLOW='.github/workflows/w21-rule30-sponsor-bands-check.yml'
CORE_MODULE='Ruliology.CellularAutomata.Rule30HorizontalVocabulary'
TARGET='Rule30.centerColumn_not_eventually_periodic'
ALLOWED_AXIOMS={'Classical.choice','propext','Quot.sound'}
STARTED=time.monotonic()
NAME=re.compile(r'[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*\Z')
def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def read_json(path):
    return json.loads(path.read_bytes().decode("utf-8"))


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True, timeout=60).strip()


def relative(name):
    path = Path(name)
    require(bool(name) and not path.is_absolute() and ".." not in path.parts,
            "unsafe relative path: " + name)
    return path


def check_file(root, name, expected):
    path = root / relative(name)
    require(path.is_file() and not path.is_symlink(), "missing regular file: " + name)
    require(path.resolve().is_relative_to(root.resolve()), "path escapes root: " + name)
    data = path.read_bytes()
    actual = {"path": name, "sha256": sha(data), "git_blob": blob(data), "bytes": len(data)}
    for key in ("sha256", "git_blob", "bytes"):
        if key in expected:
            require(expected[key] == actual[key], key + " mismatch: " + name)
    return actual


def strip_comments(source):
    """Remove nested Lean comments, retaining newlines; reject string literals.

    This packet admits ordinary theorem/definition source only. Strings, quoted
    identifiers, custom commands and elaborators are unnecessary here and are
    refused so candidate code cannot manufacture audit messages.
    """
    out, i, depth = [], 0, 0
    while i < len(source):
        if depth:
            if source.startswith("/-", i):
                depth += 1
                out.extend("  ")
                i += 2
            elif source.startswith("-/", i):
                depth -= 1
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if source[i] == "\n" else " ")
                i += 1
        elif source.startswith("/-", i):
            depth = 1
            out.extend("  ")
            i += 2
        elif source.startswith("--", i):
            end = source.find("\n", i)
            if end < 0:
                end = len(source)
            out.extend(" " * (end - i))
            i = end
        else:
            require(source[i] not in {'"', '«', '»'}, "candidate strings/quoted identifiers are disallowed")
            out.append(source[i])
            i += 1
    require(depth == 0, "unterminated Lean comment")
    return "".join(out)


def source_policy(data, expected_imports):
    source = strip_comments(data.decode("utf-8"))
    forbidden = r"\b(?:sorry|admit|axiom|axioms|native_decide|bv_decide|unsafe|run_tac|run_cmd|initialize|builtin_initialize|elab|elab_rules|macro|macro_rules|syntax|notation|scoped|infix|infixl|infixr|prefix|postfix|set_option|opaque|implemented_by|extern)\b"
    require(not re.search(forbidden, source), "candidate contains a disallowed proof or metaprogramming token")
    require("#" not in source and "skipKernelTC" not in source, "candidate contains a command/audit escape")
    imports = re.findall(r"(?m)^\s*(?:public\s+)?import\s+([A-Za-z_][A-Za-z_0-9.]*)\s*$", source)
    require(imports == expected_imports, "candidate import list differs from manifest")
    require(len(re.findall(r"\bimport\b", source)) == len(imports), "nonstandard candidate import syntax")
    require(all(x == "expose" for x in re.findall(r"@\[([^\]]*)\]", source)), "unapproved wrapper attribute")
    return {"imports": imports, "forbidden_tokens_found": [], "policy": "ordinary-declarations-v1"}



def terminate_handler(signum,frame):
    raise RuntimeError('sponsor verifier terminated by signal '+str(signum))
signal.signal(signal.SIGTERM,terminate_handler)

def resource_caps():
    allowed=sorted(os.sched_getaffinity(0));os.sched_setaffinity(0,set(allowed[:2]))

def invoke(command, cwd, results, label, env, timeout):
    remaining = 1800 - (time.monotonic() - STARTED)
    require(remaining > 0, "global research verifier deadline exceeded")
    timeout = min(timeout, remaining)
    started = time.monotonic()
    resources_before = resource_snapshot()
    with (results / (label + ".stdout.log")).open("wb") as out, (results / (label + ".stderr.log")).open("wb") as err:
        process = subprocess.Popen(command, cwd=cwd, env=env, stdout=out, stderr=err, start_new_session=True, preexec_fn=resource_caps)
        timed_out = False
        hit_mem=False;peak_rss=peak_vm=peak_threads=0
        try:
            while True:
                rss,vm,threads=0,0,0
                for proc in Path('/proc').iterdir():
                    if not proc.name.isdecimal():continue
                    try:
                        stat=(proc/'stat').read_text().rsplit(')',1)[1].split()
                        if int(stat[3])!=process.pid:continue
                        info=(proc/'status').read_text()
                        def metric(k):
                            mt=re.search(r'(?m)^'+k+r':\s+(\d+)',info);return int(mt.group(1)) if mt else 0
                        rss+=metric('VmRSS');vm+=metric('VmSize');threads+=metric('Threads')
                    except (OSError,ValueError,IndexError):pass
                peak_rss=max(peak_rss,rss);peak_vm=max(peak_vm,vm);peak_threads=max(peak_threads,threads)
                hit_mem=rss>6144*1024;timed_out=time.monotonic()-started >= timeout
                if hit_mem or timed_out:
                    try:os.killpg(process.pid,signal.SIGKILL)
                    except ProcessLookupError:pass
                    process.wait();rc=137 if hit_mem else 124;break
                try:rc=process.wait(timeout=min(.25,max(.01, timeout-(time.monotonic()-started))));break
                except subprocess.TimeoutExpired:continue
        except BaseException:
            try:os.killpg(process.pid,signal.SIGKILL)
            except ProcessLookupError:pass
            process.wait();raise
    record = {"argv": command, "cwd": str(cwd), "exit_code": rc, "timed_out": timed_out, "aggregate_rss_limit_hit": hit_mem, "process_group_peak_rss_kib": peak_rss, "process_group_peak_vm_kib": peak_vm, "process_group_peak_threads": peak_threads,
              "elapsed_seconds": round(time.monotonic() - started, 3), "timeout_seconds": round(timeout, 3),
              "resources_before": resources_before, "resources_after": resource_snapshot()}
    write_json(results / (label + ".invocation.json"), record)
    print(json.dumps({"stage": label, "exit_code": rc, "elapsed_seconds": record["elapsed_seconds"],
                      "timed_out": timed_out}, sort_keys=True), flush=True)
    return rc


def resource_snapshot():
    values = {}
    for name in ("/proc/meminfo", "/sys/fs/cgroup/memory.max", "/sys/fs/cgroup/memory.current", "/sys/fs/cgroup/memory.peak"):
        path = Path(name)
        if path.is_file():
            values[name] = path.read_text().strip()
    values["children_maxrss_kib_through_this_point"] = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    return values


def make_guard(request):
    lines = ["import " + CORE_MODULE] + ["import " + row["module"] for row in request["modules"]]
    lines.extend(["", "set_option autoImplicit false", "set_option relaxedAutoImplicit false", "", 
                  "-- Definitional guard: comparison is at one physical site measured from the later front.",
                  "example (u t k : Nat) : ("+"_root_.MathFleetW21Rule30.SponsorBands.pastDiff u t k"+") ↔ ("+"_root_.Ruliology.CellularAutomata.Rule30Jen.cell t ((k : Int) - u) ≠ _root_.Ruliology.CellularAutomata.Rule30Jen.cell u ((k : Int) - u)"+") := Iff.rfl", ""])
    audits = []
    for row in request["declarations"]:
        lines += ["example : (" + row["expected_type"] + ") := @_root_." + row["name"],
                  "#check @_root_." + row["name"]]
        marker = "W21_SPONSOR_AUDIT_" + secrets.token_hex(16)
        marker_line = len(lines) + 1
        lines += ['#print "' + marker + '"', "#print axioms _root_." + row["name"], ""]
        audits.append({"name": row["name"], "expected_type": row["expected_type"], "nonce": marker,
                       "marker_line": marker_line, "report_line": marker_line + 1})
    return "\n".join(lines) + "\n", audits


def read_messages(path):
    messages = []
    for line in path.read_bytes().decode("utf-8").splitlines():
        if not line.strip():
            continue
        message = json.loads(line)
        require(isinstance(message, dict) and isinstance(message.get("data"), str), "non-message Lean stdout")
        require(message.get("severity") != "error", "Lean reported an error")
        messages.append(message)
    return messages


def inspect_audits(messages, audits, guard_path):
    def at(message, line):
        return (message.get("fileName") == str(guard_path) and message.get("severity") == "information"
                and not message.get("caption") and message.get("pos", {}).get("line") == line
                and message.get("pos", {}).get("column") == 0)
    results = []
    for audit in audits:
        markers = [i for i, m in enumerate(messages) if m["data"] == audit["nonce"] and at(m, audit["marker_line"])]
        require(len(markers) == 1, "missing/ambiguous position-bound nonce: " + audit["name"])
        reports = [(i, m) for i, m in enumerate(messages) if at(m, audit["report_line"])]
        require(len(reports) == 1 and reports[0][0] > markers[0], "missing/ambiguous final axiom report")
        report = reports[0][1]["data"].rstrip()
        quoted = re.escape("'" + audit["name"] + "'")
        if re.fullmatch(quoted + r" does not depend on any axioms", report):
            axioms = []
        else:
            match = re.fullmatch(quoted + r" depends on axioms: \[([^\]]*)\]", report, re.S)
            require(match is not None, "unexpected axiom report for " + audit["name"])
            axioms = sorted({a.strip() for a in match.group(1).split(",") if a.strip()})
        require(set(axioms) <= ALLOWED_AXIOMS, "forbidden proof axioms: " + ", ".join(set(axioms) - ALLOWED_AXIOMS))
        results.append({**audit, "axioms": axioms, "raw_report": report, "type_guard_compiled": True})
    return results


def validate(r):
    require(r['scope']=='sponsor_kit_research_helpers' and r['target_id']==TARGET and r['sponsor_commit']==KIT and r['sponsor_repository']=='WolframInstitute/Rule30PrizeKit','sponsor scope/identity mismatch')
    require(r['packet_path']==PACKET and r['workflow_path']==WORKFLOW and r['full_target_proved'] is False and r['upstream_merged'] is False and r['official_oma_verdict'] is None and r['official_sponsor_prize_verdict'] is None,'incorrect receipt scope')
    rt=r['runtime'];require(rt['lean_toolchain']=='leanprover/lean4:v4.35.0' and rt['lean_compiler_commit']==LEAN_COMMIT and rt['lean_release_tar_sha256']==TAR_SHA and rt['lean_release_tar_bytes']==594481375 and rt['external_lake_dependencies']==[],'unapproved runtime')
    require(r['resource_limits']=={'job_timeout_minutes':45,'driver_seconds':1800,'kit_build_seconds':900,'module_or_audit_seconds':180,'max_cpu_affinity':2,'candidate_memory_mib':4096,'aggregate_rss_abort_mib':6144,'dependency_module_seconds':180,'sponsor_dependency_parallelism':1},'unapproved resource policy')
    modules=['W21Rule30.SponsorAllLateBands','W21Rule30.SponsorUniformBands','W21Rule30.SponsorVisibleEpoch'];require([m['module'] for m in r['modules']]==modules,'unexpected candidate modules')
    for i,m in enumerate(r['modules']):
        require(m['source_path']==modules[i].split('.')[-1]+'.lean' and 0<m['bytes']<65536 and m['imports']==[[CORE_MODULE],[modules[0]],[CORE_MODULE]][i],'candidate import/path mismatch')
    names=[CORE_MODULE+'.BackwardBarrier.no_periodic_strip',CORE_MODULE+'.EdgePeriod.local_return_model']+['MathFleetW21Rule30.SponsorBands.'+nm for nm in ('fixed_lag_band','all_late_past_hit','all_late_past_hamming','visible_epoch_windows_distinct')]
    require([d['name'] for d in r['declarations']]==names,'changed declaration names/order')
    for d in r['declarations']:
        s=d['expected_type'];require(isinstance(s,str) and 0<len(s)<6000 and not re.search(r'\b(?:by|sorry|admit|axiom)\b|[\n\r#"«»]|/-|--|:=',s),'invalid guard type')
    files=[x['path'] for x in rt['kit_files']];require(files==['lean/lean-toolchain','lean/lakefile.toml','lean/lake-manifest.json','lean/Ruliology/CellularAutomata/Rule30HorizontalVocabulary.lean'],'wrong dependency file list')

def snapshot(kit,r):
    require(git(kit,'rev-parse','HEAD')==KIT and not git(kit,'diff','--name-only','HEAD','--'),'sponsor checkout changed')
    require((kit/'lean/lean-toolchain').read_text().strip()=='leanprover/lean4:v4.35.0' and read_json(kit/'lean/lake-manifest.json')['packages']==[],'not dependency-free sponsor subproject')
    files=[check_file(kit,item['path'],item) for item in r['runtime']['kit_files']]
    for row in files:require(git(kit,'rev-parse','HEAD:'+row['path'])==row['git_blob'],'pinned Git blob mismatch')
    packages=kit/'lean/.lake/packages';require(not packages.exists() or not any(packages.iterdir()),'unexpected acquired Lake dependency')
    return {'sponsor_commit':KIT,'lean_project_git_tree':git(kit,'rev-parse','HEAD:lean'),'external_lake_dependencies':[],'kit_files':files}

def header_imports(source):
    # Read only the import header; any comment (including nested Lean documentation) is skipped.
    depth=0;imports=[]
    for raw in source.splitlines():
        i=0;normal=''
        while i<len(raw):
            if raw.startswith('/-',i):depth+=1;i+=2;continue
            if depth:
                if raw.startswith('-/',i):depth-=1;i+=2
                else:i+=1
                continue
            if raw.startswith('--',i):break
            normal+=raw[i];i+=1
        line=normal.strip()
        if not line or line in ('module','prelude'):continue
        match=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([A-Za-z_][A-Za-z0-9_.]*)',line)
        if match:imports.append(match[1]);continue
        require(not re.search(r'\bimport\b',line),'unknown sponsor import syntax: '+line)
        break
    return imports

def closure(kit):
    ordered=[];seen=set();visiting=set()
    def visit(mod):
        if mod in seen:return
        require(NAME.fullmatch(mod) and mod.startswith('Ruliology.') and mod not in visiting and len(seen)+len(visiting)<100,'cyclic or out-of-scope sponsor closure');visiting.add(mod)
        fname='lean/'+mod.replace('.','/')+'.lean';row=check_file(kit,fname,{})
        require(row['bytes']<8*1024**2 and row['git_blob']==git(kit,'rev-parse','HEAD:'+fname),'untrusted sponsor source')
        imports=header_imports((kit/fname).read_text());
        for imp in imports:
            if imp.startswith('Ruliology.'):visit(imp)
            else:require(imp.split('.')[0] in ('Init','Std','Lean'),'unexpected sponsor dependency: '+imp)
        visiting.remove(mod);seen.add(mod);ordered.append(dict(module=mod,imports=imports,**row))
    visit(CORE_MODULE);return ordered

def main():
    a=argparse.ArgumentParser();[a.add_argument('--'+n,type=Path,required=True) for n in ['evidence','kit','toolchain','results','work','bootstrap']];args=a.parse_args()
    evidence,kit,tchain,results,work,boot=[x.resolve() for x in (args.evidence,args.kit,args.toolchain,args.results,args.work,args.bootstrap)]
    results.mkdir(exist_ok=False,parents=True);work.mkdir(exist_ok=False,parents=True);base=evidence/PACKET;proj=kit/'lean'
    res={'schema_version':1,'target_id':TARGET,'scope':'sponsor_kit_research_helpers','sponsor_commit':KIT,'status':'infrastructure_fault','sponsor_research_kernel_checked':False,'full_target_proved':False,'official_oma_verdict':None,'official_sponsor_prize_verdict':None,'upstream_merged':False,'github_sha':os.environ.get('GITHUB_SHA'),'github_run_id':os.environ.get('GITHUB_RUN_ID'),'github_run_attempt':os.environ.get('GITHUB_RUN_ATTEMPT'),'started_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
    try:
        r=read_json(base/'request.json');validate(r);head=git(evidence,'rev-parse','HEAD');require(head==os.environ['GITHUB_SHA'] and not git(evidence,'diff','--name-only','HEAD','--'),'wrong evidence commit');res.update(evidence_commit=head,milestone=r['milestone'])
        for n in ['verify.py','request.json']:shutil.copyfile(base/n,results/n)
        shutil.copyfile(evidence/WORKFLOW,results/'workflow.yml');shutil.copytree(base/'provenance',results/'provenance')
        receipt=read_json(boot/'release.json');require(receipt=={'sha256':TAR_SHA,'bytes':594481375,'tag':'v4.35.0'},'release archive not attested')
        before=snapshot(kit,r);write_json(results/'runtime-before.json',before)
        require(not (proj/'.lake').exists(),'sponsor build was not fresh')
        for f in before['kit_files']:
            src=kit/f['path'];dst=results/'sponsor-source'/f['path'];dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,dst)
        sources=work/'sources';out=work/'lib/lean';out.mkdir(parents=True);inputs=[];policy=[]
        for m in r['modules']:
            row=check_file(base,m['source_path'],m);require(git(evidence,'rev-parse','HEAD:'+PACKET+'/'+m['source_path'])==row['git_blob'],'candidate not bound to evidence commit');inputs.append(row);data=(base/m['source_path']).read_bytes();policy.append({'module':m['module'],**source_policy(data,m['imports'])});dst=sources.joinpath(*m['module'].split('.')).with_suffix('.lean');dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(data);dst=results/'sources'/m['source_path'];dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(data)
        write_json(results/'inputs-before.json',inputs);write_json(results/'source-policy.json',policy);write_json(results/'resource-limits.json',r['resource_limits'])
        env={k:v for k,v in os.environ.items() if not k.startswith(('LEAN','ELAN','LAKE','GH_','GITHUB_','ACTIONS_','OMA_')) and k not in ('GIT_ASKPASS','SSH_ASKPASS','LD_PRELOAD','PYTHONPATH')};env.update(PATH=str(tchain/'bin')+os.pathsep+env['PATH'],LEAN_NUM_THREADS='1',LEAN_SYSROOT=str(tchain))
        lc=tchain/'bin/lean';lake=tchain/'bin/lake';binaries={n:sha((tchain/'bin'/n).read_bytes()) for n in ('lean','lake')};require(binaries=={'lean':r['runtime']['lean_binary_sha256_x86_64_linux'],'lake':r['runtime']['lake_binary_sha256_x86_64_linux']},'release binary hashes differ from first receipt');require(invoke([str(lc),'--version'],proj,results,'lean-version',env,30)==0,'version failure');version=(results/'lean-version.stdout.log').read_text().strip();require(re.fullmatch(r'Lean \(version 4\.35\.0, x86_64-unknown-linux-gnu, commit '+LEAN_COMMIT+r', Release\)',version),'version/tag commit mismatch: '+version);require(invoke([str(lake),'--version'],proj,results,'lake-version',env,30)==0,'lake version failure');write_json(results/'compiler.json',{'version':version,'release_archive_sha256':TAR_SHA,'release_archive_bytes':594481375,'binaries_sha256':binaries,'compiler_path':str(lc),'lake_path':str(lake)})
        res['status']='sponsor_dependency_build_failed';ordered=closure(kit);write_json(results/'sponsor-import-closure.json',ordered);kitlib=work/'sponsor-lib/lean';kitlib.mkdir(parents=True);env['LEAN_PATH']=str(kitlib);deadline=time.monotonic()+900;outputs={}
        for i,m in enumerate(ordered,1):
            budget=min(180,deadline-time.monotonic());require(budget>0,'aggregate sponsor dependency build deadline exceeded');original_source=kit/m['path'];product=kitlib.joinpath(*m['module'].split('.')).with_suffix('.olean');product.parent.mkdir(parents=True,exist_ok=True);label='sponsor-dependency-%03d'%i
            cmd=[str(lc),'--json','-j1','-M4096','--root='+str(proj),'-o',str(product),str(original_source)]
            require(invoke(cmd,proj,results,label,env,budget)==0,'sponsor dependency failed: '+m['module']);read_messages(results/(label+'.stdout.log'));require(product.is_file(),'missing pinned sponsor output: '+m['module']);outputs[product.relative_to(kitlib).as_posix()]=sha(product.read_bytes());write_json(results/'sponsor-build-outputs.json',outputs)
        require(ordered and ordered[-1]['module']==CORE_MODULE,'sponsor target absent');outputs={p.relative_to(kitlib).as_posix():sha(p.read_bytes()) for p in sorted(kitlib.rglob('*.olean*')) if p.is_file()};write_json(results/'sponsor-build-outputs.json',outputs);env['LEAN_PATH']=os.pathsep.join([str(out),str(kitlib)]);write_json(results/'compile-environment.json',{'LEAN_PATH':env['LEAN_PATH'],'LEAN_NUM_THREADS':'1','LEAN_SYSROOT':str(tchain),'cpu_affinity_limit':2,'dependency_parallelism':1,'sequential_lean_flags':['-j1','-M4096'],'session_rss_abort_mib':6144,'dependency_total_timeout_seconds':900,'module_max_memory_mib':4096})
        res['status']='sponsor_wrapper_compile_failed';built=[]
        for i,m in enumerate(r['modules'],1):
            src=sources.joinpath(*m['module'].split('.')).with_suffix('.lean');dest=out.joinpath(*m['module'].split('.')).with_suffix('.olean');dest.parent.mkdir(parents=True,exist_ok=True);label='module-'+str(i);require(invoke([str(lc),'--json','-j1','-M4096','-DautoImplicit=false','-DrelaxedAutoImplicit=false','--root='+str(sources),'-o',str(dest),str(src)],sources,results,label,env,180)==0,'candidate module failed: '+m['module']);read_messages(results/(label+'.stdout.log'));require(dest.is_file(),'no Lean output');built.append({'module':m['module'],'olean_sha256':sha(dest.read_bytes())});write_json(results/'module-outputs.json',built)
        guard,audits=make_guard(r);g=sources/'W21SponsorBandAudit.lean';g.write_text(guard);shutil.copyfile(g,results/'AuditGuard.lean');write_json(results/'audit-requests.json',audits);res['status']='sponsor_research_audit_failed';require(invoke([str(lc),'--json','-j1','-M4096','-DautoImplicit=false','-DrelaxedAutoImplicit=false','--root='+str(sources),str(g)],sources,results,'axiom-audit',env,180)==0,'explicit sponsor type/axiom guard failed');checked=inspect_audits(read_messages(results/'axiom-audit.stdout.log'),audits,g);write_json(results/'axiom-reports.json',checked)
        after=snapshot(kit,r);write_json(results/'runtime-after.json',after);require(before==after and closure(kit)==ordered,'sponsor dependency changed');require(outputs=={p.relative_to(kitlib).as_posix():sha(p.read_bytes()) for p in sorted(kitlib.rglob('*.olean*')) if p.is_file()},'sponsor outputs changed during wrapper check');require(binaries=={n:sha((tchain/'bin'/n).read_bytes()) for n in ('lean','lake')},'compiler changed during check');after_inputs=[check_file(base,m['source_path'],m) for m in r['modules']];write_json(results/'inputs-after.json',after_inputs);require(inputs==after_inputs,'source changed during check');
        for m in r['modules']:check_file(sources,m['module'].replace('.','/')+'.lean',m)
        require(not git(evidence,'diff','--name-only','HEAD','--'),'evidence checkout changed');res.update(status='sponsor_research_kernel_checked',sponsor_research_kernel_checked=True,checked_worker_declarations=[d['name'] for d in r['declarations'] if d['origin']=='worker_wrapper'],checked_existing_sponsor_prerequisites=[d['name'] for d in r['declarations'] if d['origin']=='sponsor_prerequisite'],axiom_union=sorted({a for x in checked for a in x['axioms']}),lean_version=version,same_site_definition_guard=True)
    except Exception as error:res['error']=str(error)
    finally:
        res['completed_at_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat();res['elapsed_seconds']=round(time.monotonic()-STARTED,3);write_json(results/'resources-at-end.json',resource_snapshot());write_json(results/'result.json',res);print(json.dumps(res,sort_keys=True))
    return 0 if res['sponsor_research_kernel_checked'] else 1

if __name__=='__main__':sys.exit(main())
