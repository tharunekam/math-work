#!/usr/bin/env python3
"""Verify the split arithmetic certificate with the exact native Init runtime.

This is a research helper check, not a registered-problem verdict. The
independent leanchecker process replays each module's new safe declarations
using Lean's own kernel and authentic imports. It is not an external kernel.
"""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time
import traceback

SESSION = "sess-20261210-0100-a62e"
PACKET = "verification/pointwise-representability/session-a62e/arithmetic-split"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
INDEX_BLOB = "d5be4eeabdd4bb9b19b25b5203a6737b7944e788"
INDEX_SHA256 = "45a0bab43587fae208af4696b80127807d789b2d41e22f6c22c9033e762a56a0"
NAMESPACE = "SunDigitArithmeticDataA62e"
STATES = "SunDigitArithmeticStatesA62e"
BLOCKS = ["SunDigitArithmeticBlock" + str(i).zfill(2) + "A62e" for i in range(0,29,5)]
ORDER = ["SunDigitArithmeticGuardsA62e", STATES, *BLOCKS, NAMESPACE]
FROZEN_PATH = "lemmas/SunPeelingCertificateA639.lean"
FROZEN_MODULE = "SunPeelingCertificateA639"
FROZEN_COMMIT = "db79ccd269d3ebb8cf1eff2d3e2710ad52728ea1"
FROZEN_BLOB = "31e34dbb582fbcb5bdc3c6e7d263b9905ffbdc1f"
FROZEN_SHA256 = "681e6d4466e6f95a64dd4d72385cd639d5ccdef83c27c7461e306244f8440686"
FROZEN_PRIVATE = [FROZEN_MODULE + ".chunk" + str(i) + "_verified" for i in range(29)]
FROZEN_OWNER = "sess-20261210-0037-a639"
FROZEN_PUBLIC = [FROZEN_MODULE + "." + n for n in ["checkSegment_append","peeling_verified","table_sizes","digit_budgets","every_digit_has_spare","exact_charge_total","exact_period","core_period","all_table_moduli_divide","core_moduli_divide","exact_axis_lower_bounds","core_budget_identity","core_budget_strict","exact_restoration_factor","positive_bound"]]
FROZEN_IMPORTS = ["Init.Classical","Init.Omega","Init.Data.List.Count","Init.Data.List.Range","Init.Data.List.Nat","Init.Data.Nat.Mod"]
PREFIX="lean-4.33.1-linux/"
URL="https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst"
ARCHIVE="890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
BINARIES={"lean":"e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550",
          "leanchecker":"84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0"}
FLAGS = ["-j1", "-DElab.async=false", "-DwarningAsError=true", "-DautoImplicit=false",
         "-DrelaxedAutoImplicit=false", "-DmaxHeartbeats=4000000", "-DmaxRecDepth=4096"]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
IDENT = r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"

def require(condition, message):
    if not condition: raise ValueError(message)

def sha256(data): return hashlib.sha256(data).hexdigest()
def now(): return datetime.datetime.now(datetime.timezone.utc).isoformat()

def strip_comments_strings(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i): depth, i = depth + 1, i + 2
            elif text.startswith("-/", i): depth, i = depth - 1, i + 2
            else:
                if text[i] == "\n": out.append("\n")
                i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
            out.append(" ")
        elif text.startswith("/-", i):
            depth, i = 1, i + 2
            out.append(" ")
        elif text[i] == '"':
            i, closed = i + 1, False
            while i < len(text):
                if text[i] == "\\": i += 2
                elif text[i] == '"':
                    i, closed = i + 1, True
                    break
                else:
                    if text[i] == "\n": out.append("\n")
                    i += 1
            require(closed, "unterminated string")
            out.append(" ")
        else:
            out.append(text[i]); i += 1
    require(depth == 0, "unterminated comment")
    return "".join(out)


def git_blob(raw):
    return hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()

def emit(label, data):
    print(label+" "+json.dumps(data, ensure_ascii=True, separators=(",",":")), flush=True)

def census(raw, namespace, allow_private=False, state_literals=False):
    code = strip_comments_strings(raw.decode("utf-8"))
    forbidden = r"\b(?:sorry|admit|axiom|unsafe|partial|native_decide|run_tac|implemented_by|initialize|elab|macro|syntax|extern|skipKernelTC|trustCompiler)\b|#\s*(?:eval|exec)"
    require(not re.search(forbidden, code), "prohibited declaration or proof bypass")
    require(not re.search(r"\bset_option\s+(?:warningAsError|Elab\.async|autoImplicit|relaxedAutoImplicit)\b", code), "source overrides strict compiler flags")
    stack, names, private_names = [], [], []
    for line in code.splitlines():
        text = line.strip()
        opening = re.fullmatch(r"namespace\s+(" + IDENT + r")", text)
        section = re.fullmatch(r"(?:noncomputable\s+)?section(?:\s+(" + IDENT + r"))?", text)
        ending = re.fullmatch(r"end(?:\s+(" + IDENT + r"))?", text)
        if opening: stack.append(("namespace", opening[1]))
        elif section: stack.append(("section", section[1] or ""))
        elif ending:
            require(stack, "unmatched namespace/section end")
            _, label = stack.pop()
            require(not ending[1] or ending[1] == label, "mismatched namespace/section end")
        else:
            declaration = re.match(r"(?:@\[[^\]]*\]\s*)*(?:(protected|private)\s+)?(?:theorem|lemma)\s+(" + IDENT + r")\b", text)
            if declaration:
                require(declaration[1] != "private" or allow_private, "private theorem only allowed in the two exact pinned finite certificates")
                prefix = ".".join(label for kind, label in stack if kind == "namespace")
                name = prefix + "." + declaration[2] if prefix else declaration[2]
                require(name.startswith(namespace + "."), "theorem outside expected namespace: " + name)
                (private_names if declaration[1] == "private" else names).append(name)
    require(not stack, "unclosed namespace/section")
    require((bool(names) != state_literals) and len(names) == len(set(names)), "unexpected empty or duplicate theorem census")
    require(len(private_names) == len(set(private_names)), "duplicate private theorem")
    require(len(names) + len(private_names) == len(re.findall(r"\b(?:theorem|lemma)\b", code)), "unsupported theorem declaration syntax")
    return code, names, private_names


def authenticate(entry, raw):
    require(sha256(raw)==entry["sha256"] and git_blob(raw)==entry["blob"] and len(raw)==entry["utf8_bytes"], "source hashes or byte count differ")
    mod, namespace = entry["module"], entry["namespace"]
    code, names, private = census(raw, namespace, allow_private=mod in (FROZEN_MODULE,NAMESPACE), state_literals=(mod==STATES))
    require(names==entry["public_theorems"] and private==entry["private_theorems"], "source theorem census differs")
    imports = re.findall(r"(?m)^\s*import\s+([^\s]+)",code)
    require(imports==entry["imports"] and len(imports)==len(re.findall(r"\bimport\b",code)), "source imports differ")
    if mod != FROZEN_MODULE:
        for key, kind in (("definitions","def"),("instances","instance")):
            decls = re.findall(r"(?m)^\s*"+kind+r"\s+("+IDENT+r")\b",code)
            require([namespace+"."+n for n in decls]==entry[key], "source "+key+" differ")
        require((mod!=STATES or len(entry["definitions"])==85), "expected 85 literal boundary definitions")
    return imports

def approved_modules(index):
    entries = index["modules"]
    require([e["module"] for e in entries]==ORDER, "invalid ordered module list")
    dep = dict(index["external_certificate"])
    require((dep["source"],dep["stage_as"],dep["module"])==(FROZEN_PATH,FROZEN_MODULE+".lean",FROZEN_MODULE), "wrong frozen module")
    require(dep["blob"]==FROZEN_BLOB and dep["sha256"]==FROZEN_SHA256, "wrong frozen dependency")
    dep.update(role="frozen_dependency", owner_session=FROZEN_OWNER, source_commit=FROZEN_COMMIT,
               namespace=FROZEN_MODULE, imports=FROZEN_IMPORTS, public_theorems=FROZEN_PUBLIC,
               private_theorems=FROZEN_PRIVATE, definitions=[], instances=[])
    seen, public = {FROZEN_MODULE}, set()
    for item in entries:
        name=item["module"]
        require(item["source"]==PACKET+"/"+name+".lean" and item["stage_as"]==name+".lean", "noncanonical module path")
        require(item["namespace"]==NAMESPACE and all(n in seen or n.startswith("Init.") for n in item["imports"]), "unexpected import closure")
        require(item["private_theorems"]==([NAMESPACE+".arithmetic_terminal_verified"] if name==NAMESPACE else []), "wrong private census")
        for key in ("public_theorems","definitions","instances"):
            for decl in item[key]:
                require(re.fullmatch(IDENT,decl) and decl.startswith(NAMESPACE+".") and decl not in public, "invalid or duplicate public declaration")
                public.add(decl)
        item.update(role="session_helper",owner_session=SESSION)
        seen.add(name)
    require(sum(len(e["public_theorems"]) for e in entries)==36 and len(public)==129,"incomplete arithmetic source census")
    return [dep,*entries]

def install(rt):
    archive = rt/"lean-4.33.1-linux.tar.zst"
    subprocess.run(["curl","-fsSL","--retry","3","--max-time","180","-o",str(archive),URL],check=True,timeout=240)
    with archive.open("rb") as f:
        digest = hashlib.file_digest(f,"sha256").hexdigest()
    require(archive.stat().st_size==570405234 and digest==ARCHIVE,"Lean release digest mismatch")
    subprocess.run(["tar","--zstd","-xf",str(archive),"-C",str(rt)],check=True,timeout=150)
    archive.unlink()
    bindir = rt/PREFIX/"bin"
    for name, expected in BINARIES.items():
        require(sha256((bindir/name).read_bytes())==expected, "native binary digest differs: "+name)
    return bindir

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ("evidence","dependency","request","results"):
        parser.add_argument("--"+key, required=True, type=Path)
    args=parser.parse_args()
    for key in ("evidence","dependency","request","results"):
        setattr(args,key,getattr(args,key).resolve())
    start=time.monotonic()
    deadline=start+840
    out=args.results
    out.mkdir(parents=True,exist_ok=True)
    project=out/"project"
    project.mkdir()
    logs=out/"logs"
    logs.mkdir()
    report={"kind":"research_helper_compile","session_id":SESSION,"state":"incomplete",
            "registered_root":False,"official_checker_run":False,"external_verifier":False,
            "independent_process":True,"runtime_kind":"Lean Init only; no Mathlib dependency",
            "replay_scope":"Each staged module's safe declarations replayed against verified imports in a separate Lean kernel process.",
            "private_audit_scope":"Exact source census plus kernel replay; public theorem axiom reports include private dependencies transitively.",
            "started_at":now(),"commands":[],"modules":[],"named_axioms":{},"declaration_axioms":{},
            "run_id":os.environ.get("GITHUB_RUN_ID"),"run_attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),
            "verifier_sha256":sha256(Path(__file__).read_bytes()),"flags":FLAGS,"budget_seconds":840}
    env={k:os.environ[k] for k in ("HOME","PATH","LANG","LC_ALL","TZ","TMPDIR") if k in os.environ}
    env.update(LEAN_PATH=str(project),LEAN_NUM_THREADS="1")
    def checkpoint():
        report["elapsed_seconds"]=round(time.monotonic()-start,3)
        temp=out/"receipt.tmp"
        temp.write_text(json.dumps(report,ensure_ascii=False,indent=2)+"\n")
        temp.replace(out/"receipt.json")
    def run(label, argv, cwd=project, limit=300):
        argv=[str(a) for a in argv]
        begin=time.monotonic()
        timeout=min(float(limit),deadline-begin)
        require(timeout>1, "runtime budget exhausted before "+label)
        emit("SPLIT_START",{"label":label,"timeout_seconds":round(timeout,1)})
        try:
            p=subprocess.run(argv,cwd=cwd,env=env,capture_output=True,timeout=timeout)
            rc,stdout,stderr=p.returncode,p.stdout,p.stderr
        except subprocess.TimeoutExpired as e:
            rc,stdout,stderr=124,e.stdout or b"",e.stderr or b""
        (logs/(label+".stdout")).write_bytes(stdout)
        (logs/(label+".stderr")).write_bytes(stderr)
        (logs/(label+".exit")).write_text(str(rc)+"\n")
        cmd={"label":label,"argv":argv,"cwd":str(cwd),"exit_code":rc,
             "seconds":round(time.monotonic()-begin,3),"stdout_sha256":sha256(stdout),"stderr_sha256":sha256(stderr),
             "stdout_bytes":len(stdout),"stderr_bytes":len(stderr)}
        report["commands"].append(cmd)
        emit("SPLIT_COMMAND",cmd)
        checkpoint()
        if rc or stderr:
            emit("SPLIT_DIAGNOSTIC",{"label":label,"stdout":stdout.decode(errors="replace")[-10000:],
                                      "stderr":stderr.decode(errors="replace")[-5000:]})
        require(rc==0,label+" exited "+str(rc))
        if label.endswith(("-compile","-replay","-audit")):
            require(not stderr,label+" emitted stderr")
        return stdout
    def committed(root, ref, rel, label):
        raw=(root/rel).read_bytes()
        require(raw==run(label,["git","show",ref+":"+rel],cwd=root,limit=30),"checkout differs from commit: "+rel)
        return raw
    def compile_replay(entry):
        name=entry["module"]
        path=project/(name+".lean")
        obj=path.with_suffix(".olean")
        stdout=run(name+"-compile",[lean,*FLAGS,"--root=.","--json","-o",obj,path.name])
        require(not stdout.strip(),"strict compile emitted unexpected diagnostics for "+name)
        hashes={p.name:sha256(p.read_bytes()) for p in sorted(project.glob(obj.name+"*")) if p.is_file()}
        require(obj.name in hashes,"compiler object missing for "+name)
        entry.update(objects=hashes,compile="passed",state="compiled_pending_replay")
        checkpoint()
        replay=run(name+"-replay",[checker,"-v",name])
        require("replaying "+name in replay.decode().splitlines(),"kernel replay did not identify "+name)
        require(all(sha256((project/p).read_bytes())==h for p,h in hashes.items()),"object changed during replay")
        require(sha256(path.read_bytes())==entry["sha256"],"source changed during replay")
        entry.update(kernel_replay="passed",state="compiled_and_replayed_pending_axiom_audit")
        checkpoint()
    def audit(entry):
        name=entry["module"]
        decls=entry["public_theorems"]+entry["definitions"]+entry["instances"]
        require(decls and len(set(decls))==len(decls),"missing/duplicate public audit for "+name)
        lines=["prelude","import "+name,"","/-! Exact public declaration and axiom census. -/",""]
        expected={}
        for n in decls:
            lines.append("#check @_root_."+n)
            type_line=len(lines)
            lines.append("#print axioms _root_."+n)
            expected[len(lines)]=(n,type_line)
        path=project/("Audit"+name+".lean")
        path.write_text("\n".join(lines)+"\n")
        entry["audit_source_sha256"]=sha256(path.read_bytes())
        stdout=run(name+"-audit",[lean,*FLAGS,"--root=.","--json",path.name],limit=90)
        messages=[json.loads(s) for s in stdout.decode().splitlines() if s.strip()]
        require(len(messages)==2*len(decls),"unexpected diagnostic count for "+name)
        infos={}
        for m in messages:
            pos=m.get("pos",{})
            require(m.get("severity")=="information" and Path(m.get("fileName","")).name==path.name and pos.get("column")==0,"foreign diagnostic in "+name)
            require(pos.get("line") not in infos,"duplicate audit line in "+name)
            infos[pos["line"]]=m["data"]
        per_module={}
        for line,(n,type_line) in expected.items():
            typ,ax=infos.get(type_line,""),infos.get(line,"").strip()
            require(n in typ,"missing named type for "+n)
            if ax=="'"+n+"' does not depend on any axioms":
                axioms=set()
            else:
                m=re.fullmatch(re.escape("'"+n+"'")+r" depends on axioms:\s*\[([^\]]*)\]",ax)
                require(m,"unexpected axioms output for "+n+": "+ax)
                axioms={a.strip() for a in m[1].split(",") if a.strip()}
            require(axioms<=ALLOWED_AXIOMS,"unapproved axiom for "+n)
            per_module[n]={"type":typ,"axioms":sorted(axioms),"report":ax}
        for n,info in per_module.items():
            field="named_axioms" if n in entry["public_theorems"] else "declaration_axioms"
            require(n not in report[field],"duplicate declaration across modules: "+n)
            report[field][n]=info
        return per_module
    try:
        commit=os.environ["GITHUB_SHA"]
        require(run("source-commit",["git","rev-parse","HEAD"],args.evidence,30).decode().strip()==commit,"source ref mismatch")
        require(run("frozen-commit",["git","rev-parse","HEAD"],args.dependency,30).decode().strip()==FROZEN_COMMIT,"frozen dependency ref mismatch")
        report["source_commit"]=commit
        require(args.request==args.evidence/PACKET/"source-index.json","unexpected request path")
        raw=committed(args.evidence,commit,PACKET+"/source-index.json","source-index")
        require(sha256(raw)==INDEX_SHA256 and git_blob(raw)==INDEX_BLOB,"index digest differs")
        index=json.loads(raw)
        (out/"source-index.json").write_bytes(raw)
        report["source_index"]={"git_blob":INDEX_BLOB,"sha256":INDEX_SHA256}
        plan_ref=index["plan"]
        plan_raw=committed(args.evidence,commit,PACKET+"/arithmetic-plan.json","source-plan")
        require(sha256(plan_raw)==plan_ref["sha256"] and git_blob(plan_raw)==plan_ref["blob"],"plan digest differs")
        (out/"arithmetic-plan.json").write_bytes(plan_raw)
        plan=json.loads(plan_raw)
        require([(e["module"],e["sha256"],e["public_theorems"]) for e in index["modules"]]==
                [(e["name"],e["sha256"],e["public_theorems"]) for e in plan["modules_in_compile_order"]],"index/plan disagreement")
        modules=approved_modules(index)
        for item in modules:
            frozen=item["module"]==FROZEN_MODULE
            root,ref=(args.dependency,FROZEN_COMMIT) if frozen else (args.evidence,commit)
            raw=committed(root,ref,item["source"],"source-"+item["module"])
            authenticate(item,raw)
            (project/item["stage_as"]).write_bytes(raw)
            item.update(source_commit=ref,state="source_authenticated")
            report["modules"].append(item)
            emit("SPLIT_SOURCE",{"module":item["module"],"blob":item["blob"],"sha256":item["sha256"],"imports":item["imports"]})
            checkpoint()
        bindir=install(Path(os.environ["RUNNER_TEMP"]))
        env["PATH"]=str(bindir)+os.pathsep+env.get("PATH","")
        lean,checker=bindir/"lean",bindir/"leanchecker"
        version=run("lean-version",[lean,"--version"],limit=30).decode().strip()
        require("version 4.33.1" in version and LEAN_COMMIT in version,"unexpected native release")
        report["runtime"]={"version":version,"release_sha256":ARCHIVE,"archive_bytes":570405234,"url":URL,
                           "binary_sha256":BINARIES,"lean_path":env["LEAN_PATH"],"lean_num_threads":1}
        emit("SPLIT_RUNTIME",report["runtime"])
        baseline="prelude\nimport Init\n\n/-! Native Init verification baseline. -/\nnamespace SunSplitBaselineA62e\n/-- The closed baseline declaration. -/\ntheorem truth : True := True.intro\nend SunSplitBaselineA62e\n"
        (project/"SunSplitBaselineA62e.lean").write_text(baseline)
        base={"module":"SunSplitBaselineA62e","sha256":sha256(baseline.encode())}
        report["baseline"]=base
        compile_replay(base)
        base["state"]="compiled_and_replayed"
        passed=set()
        for item in modules:
            mod=item["module"]
            try:
                missing=[n for n in item["imports"] if not n.startswith("Init.") and n not in passed]
                if missing:
                    item.update(state="blocked",missing_imports=missing)
                elif deadline-time.monotonic()<1:
                    item.update(state="budget_exhausted")
                else:
                    compile_replay(item)
                    named=audit(item)
                    item.update(state="accepted",audited_public_theorems=len(item["public_theorems"]),
                                audited_public_definitions_and_instances=len(item["definitions"])+len(item["instances"]))
                    passed.add(mod)
                    emit("SPLIT_MODULE_ACCEPTED",{"source_commit":item["source_commit"],"module":item,"named_audits":named})
            except Exception as exc:
                item.update(state="failed",failure=type(exc).__name__+": "+str(exc))
                (logs/(mod+"-failure.txt")).write_text(traceback.format_exc())
            if item["state"]!="accepted":
                emit("SPLIT_MODULE_INCOMPLETE",item)
            checkpoint()
        require(len(passed)==len(modules),"one or more modules failed, were blocked, or exceeded the budget")
        require(len(report["named_axioms"])==51 and len(report["declaration_axioms"])==93,"incomplete exact declaration audit")
        report["state"]="accepted"
    except Exception as exc:
        report["state"]="failed"
        report["failure"]={"type":type(exc).__name__,"message":str(exc)}
        (out/"failure.txt").write_text(traceback.format_exc())
        emit("SPLIT_FAILURE",report["failure"])
    finally:
        report["finished_at"]=now()
        checkpoint()
        emit("SPLIT_RECEIPT",report)
        emit("SPLIT_SUMMARY",{"state":report["state"],"receipt_sha256":sha256((out/"receipt.json").read_bytes()),
                              "public_theorems":len(report["named_axioms"]),"other_declarations":len(report["declaration_axioms"]),
                              "registered_root":False})
    return 0 if report["state"]=="accepted" else 1

if __name__=="__main__":
    raise SystemExit(main())
