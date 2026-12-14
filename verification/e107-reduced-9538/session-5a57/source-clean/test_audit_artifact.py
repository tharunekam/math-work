"""Synthetic parser fixtures only; not Lean proof evidence.
Input JSON payload keys: reader, quadrant, request, driver, workflow, audit_source, configs,
negative_tests. Supply the exact blobs identified by the companion execution receipt.
The private test namespace substitutes source-contract pins only for synthetic data;
the production reader and its embedded reviewed pins are never changed.
"""
import json
import sys
with open(sys.argv[1], "r") as fixture_input:
    payload = json.load(fixture_input)

import copy, io, json, pathlib, tempfile, zipfile, hashlib, ast, warnings
ast.parse(payload["reader"])
ns={"__name__":"synthetic_parser_test"}
exec(compile(payload["reader"],"audit_artifact.py","exec"),ns)
fp=ns["fingerprint_bytes"]
q=payload["quadrant"]
request=copy.deepcopy(payload["request"]);request["enabled"]=True
P=pathlib.PurePosixPath
formal=P("/home/runner/work/math-work/math-work/formal")
output=P("/home/runner/work/_temp/result")
build=output/"native/build";sdk=output.parent/"lean-4.33.1-linux"
files={}
row_sources={}
for row in request["modules"]:
    src=(payload["audit_source"] if row["module"]==request["audit"]["module"]
         else "".join("import "+d+"\n" for d in row["imports"])+"-- SYNTHETIC PARSER FIXTURE, NOT A LEAN PROOF\n")
    row.update(fp(src.encode()))
    row_sources[row["module"]]=src
# Only the private test namespace admits the synthetic source contract.
# The production reader source and its embedded reviewed pins remain unchanged.
ns["PINS"]=copy.deepcopy(ns["PINS"])
ns["PINS"]["requests"][str(q)]=hashlib.sha256(ns["canonical"](dict(request,enabled=False))).hexdigest()
req_path=ns["PINS"]["request_prefix"]+f"quadrant{q}.request.json"
wf_path=f".github/workflows/e107-quadrant{q}-5a57.yml"
controls={ns["PINS"]["driver_path"]:payload["driver"].encode(),req_path:json.dumps(request,indent=2).encode(),wf_path:payload["workflow"].encode()}
control_pins={k:fp(v) for k,v in controls.items()}
binding={"schema":"e107-source-clean-binding/v1","quadrant":q,"repository":ns["PINS"]["repository"],"branch":ns["PINS"]["branch"],"head_sha":"f"*40,"run_id":900000+q,"run_attempt":1,"job_id":800000+q,"workflow_id":700000+q,"controls":control_pins}
api="https://api.github.com/repos/"+binding["repository"];web="https://github.com/"+binding["repository"]
rid=binding["run_id"]
run={"id":rid,"run_attempt":1,"workflow_id":binding["workflow_id"],"repository":{"full_name":binding["repository"],"id":1},"head_repository":{"full_name":binding["repository"],"id":1},"head_branch":binding["branch"],"head_sha":binding["head_sha"],"head_commit":{"id":binding["head_sha"]},"event":"push","path":wf_path,"url":f"{api}/actions/runs/{rid}","html_url":f"{web}/actions/runs/{rid}","status":"completed","conclusion":"success"}
job={"id":binding["job_id"],"run_id":rid,"run_attempt":1,"head_sha":binding["head_sha"],"head_branch":binding["branch"],"run_url":run["url"],"url":f'{api}/actions/jobs/{binding["job_id"]}',"name":f"quadrant{q}-source-clean","status":"completed","conclusion":"success","labels":["ubuntu-24.04"],"steps":[{"name":f"Compile exact quadrant {q} graph and independently replay each candidate","status":"completed","conclusion":"success"},{"name":"Preserve source graph runtime commands objects and complete receipt","status":"completed","conclusion":"success"}]}
jobs={"total_count":1,"jobs":[job]}
artifact={"id":600000+q,"expired":False,"name":f"e107-quadrant{q}-source-clean-5a57-{rid}-1","url":f"{api}/actions/artifacts/{600000+q}","archive_download_url":f"{api}/actions/artifacts/{600000+q}/zip","workflow_run":{"id":rid,"head_sha":binding["head_sha"],"head_branch":binding["branch"],"repository_id":1,"head_repository_id":1}}
for name,data in controls.items():files["provenance/"+name]=data
files["setup/workflow.yml"]=controls[wf_path]
for name,data in payload["configs"].items():files["runtime/"+name]=data.encode()
packages=json.loads(payload["configs"]["lake-manifest.json"])["packages"]
version="Lean (version 4.33.1, fixture, commit "+request["runtime"]["lean_commit"]+", Release)"
files["setup/lean-version.txt"]=(version+"\n").encode()
boundaries={}
for name in ns["BOUNDARY"]:
    root=formal/(".lake/build/lib/lean" if name.startswith("FormalConjectures.") else ".lake/packages/mathlib/.lake/build/lib/lean")
    primary=root/ns["module_path"](name).with_suffix(".olean")
    boundaries[name]={"path":str(primary),"objects":{primary.name:fp(("olean-SYNTHETIC-runtime-"+name).encode())}}
roots=[str(build),str(formal/".lake/build/lib/lean"),str(formal/".lake/packages/mathlib/.lake/build/lib/lean"),str(sdk/"lib/lean")]
receipt={"schema":"e107-source-clean-quadrant-receipt-v1","session":ns["PINS"]["session"],"mode":"SOURCE_CLEAN","complete":True,"quadrant_proved":True,"failure":None,"official_stock_accepted":False,"peer_artifact_reused":False,"root_problem_proved":False,"publication_performed":False,"github_sha":binding["head_sha"],"driver_commit":binding["head_sha"],"github_run_id":str(rid),"github_run_attempt":"1","source_commit":ns["PINS"]["source_commit"],"upstream_commit":ns["PINS"]["upstream_commit"],"control_pins":control_pins,"quadrant":q,"theorem":request["theorem"],"target":request["target"],"execution":request["execution"],"modules":request["modules"],"audit_contract":request["audit"],"native_module_count":len(request["modules"]),"literal_type_examples":len(request["audit"]["examples"]),"native":{},"commands":[],"runtime":{"pins":request["runtime"],"version":version,"packages":packages},"native_search_roots_reported":roots+[roots[-1]],"native_search_roots":roots,"external_imports_before":boundaries}
def add_command(label,argv,cwd,seconds,stdout=b"",stderr=b""):
    i=len(receipt["commands"])
    rec={"label":label,"argv":argv,"cwd":str(cwd),"utc":f"2026-12-14T06:30:{i:02d}+00:00","timeout_seconds":seconds,"kill_grace_seconds":30,"completed":True,"exit_code":0,"seconds":0.1}
    rec["executed_argv"]=["/usr/bin/time","-v","-o",str(output/"raw"/(label+".resources")),"timeout","--kill-after=30s",str(seconds)+"s",*argv]
    for kind,data in (("stdout",stdout),("stderr",stderr),("resources",b"\tExit status: 0\n")):
        path="raw/"+label+"."+kind;rec[kind]=path;rec[kind+"_sha256"]=fp(data)["sha256"];files[path]=data
    receipt["commands"].append(rec)
    return rec
add_command("pinned-formal-base",[str(sdk/"bin/lake"),"build","FormalConjectures.ErdosProblems.\u00ab107\u00bb"],formal,1200)
families={}
for row in request["modules"]:
    name=row["module"];rel=ns["module_path"](name);path="native/build/"+str(rel.with_suffix(".lean"))
    source=row_sources[name];files[path]=source.encode()
    family={}
    for suffix in (".olean",".olean.private"):
        opath="native/build/"+str(rel.with_suffix(suffix));data=("olean-SYNTHETIC-"+name+suffix).encode();files[opath]=data;family[P(opath).name]=fp(data)
    families[name]=family
    imports={d:(boundaries[d] if d in boundaries else {"path":str(build/ns["module_path"](d).with_suffix(".olean")),"objects":families[d]}) for d in row["imports"]}
    msgs=[];reports=[]
    if name==request["audit"]["module"]:
        positions=ns["audit_positions"](source,request["audit"])
        msgs=[{"severity":"information","fileName":P(path).name,"pos":{"line":line,"column":0},"data":f"'{term}' depends on axioms: [propext, Classical.choice, Quot.sound]"} for line,term in positions]
        reports=[{"name":term,"axioms":["propext","Classical.choice","Quot.sound"],"message":m} for (_,term),m in zip(positions,msgs)]
        receipt["recursive_axiom_reports"]=reports
    stdout=("\n".join(json.dumps(m) for m in msgs)+("\n" if msgs else "")).encode()
    compiler=add_command("native-"+name+"-compiler",[str(sdk/"bin/lean"),*request["execution"]["strict_compiler_flags"],"-o",str(rel.with_suffix(".olean")),str(rel.with_suffix(".lean"))],build,1800,stdout)
    kernel=add_command("native-"+name+"-kernel",[str(sdk/"bin/leanchecker"),"-v",name],build,1800,("replaying "+name+"\n").encode())
    receipt["native"][name]={"complete":True,"source":ns["pin"](row),"objects":family,"imports":imports,"compiler":compiler,"kernel":kernel,"diagnostics":msgs,"axiom_reports":reports}
base={"files":files,"receipt":receipt,"run":run,"jobs":jobs,"artifact":artifact,"binding":binding}
passed=[]
workspace=pathlib.Path("/workspace/scratch/4a9587a81800");workspace.mkdir(parents=True,exist_ok=True)
with tempfile.TemporaryDirectory(dir=workspace,prefix="artifact_reader_test_") as td:
    td=pathlib.Path(td)
    def exercise(label,change=None,reject=False,zip_extra=None):
        d=copy.deepcopy(base)
        if change:change(d)
        fs=d["files"];rc=d["receipt"]
        for c in rc["commands"]:
            for kind in ("stdout","stderr","resources"):
                c[kind+"_sha256"]=fp(fs[c[kind]])["sha256"]
            fs["raw/"+c["label"]+".json"]=json.dumps(c).encode()
        fs["receipt.json"]=json.dumps(rc).encode()
        fs["SHA256SUMS"]="".join(fp(v)["sha256"]+"  "+k+"\n" for k,v in sorted(fs.items()) if k!="SHA256SUMS").encode()
        path=td/(str(len(passed))+".zip")
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            with zipfile.ZipFile(path,"w",zipfile.ZIP_DEFLATED) as z:
                for k,v in fs.items():z.writestr(k,v)
                if zip_extra:zip_extra(z)
        art=d["artifact"];art["size_in_bytes"]=path.stat().st_size;art["digest"]="sha256:"+fp(path.read_bytes())["sha256"]
        if label=="wrong ZIP API digest":art["digest"]="sha256:"+"0"*64
        try:
            arc=ns["Archive"](path,art)
            try:result=ns["verify"](d["binding"],request,controls,d["run"],d["jobs"],art,arc)
            finally:arc.z.close()
        except Exception as e:
            if not reject:raise AssertionError(label+" unexpected failure: "+str(e)) from e
            passed.append({"case":label,"rejected":True,"reason":str(e)})
        else:
            if reject:raise AssertionError("Accepted deliberately invalid fixture: "+label)
            assert result["native_module_count"]=={3:27,4:20}[q]
            passed.append({"case":label,"accepted_synthetic_structure":True})
    exercise(f"Q{q} byte-complete synthetic archive structure")
    if payload.get("negative_tests",True):
        exercise("wrong run head",lambda d:d["run"].update(head_sha="0"*40),True)
        exercise("wrong run event",lambda d:d["run"].update(event="workflow_dispatch"),True)
        exercise("unfinished run",lambda d:d["run"].update(status="in_progress",conclusion=None),True)
        exercise("different attempt",lambda d:d["run"].update(run_attempt=2),True)
        exercise("wrong actual job",lambda d:d["jobs"]["jobs"][0].update(id=1),True)
        exercise("missing proof step",lambda d:d["jobs"]["jobs"][0].update(steps=d["jobs"]["jobs"][0]["steps"][1:]),True)
        exercise("wrong artifact run",lambda d:d["artifact"]["workflow_run"].update(id=1),True)
        exercise("wrong ZIP API digest",None,True)
        exercise("incomplete native receipt",lambda d:d["receipt"].update(complete=False),True)
        exercise("unowned stock acceptance",lambda d:d["receipt"].update(official_stock_accepted=True),True)
        exercise("wrong literal target",lambda d:d["receipt"].update(target="True"),True)
        exercise("missing compiler/kernel pair",lambda d:d["receipt"]["commands"].pop(),True)
        exercise("nonzero command",lambda d:d["receipt"]["commands"][1].update(exit_code=1),True)
        exercise("wrong compiler command",lambda d:d["receipt"]["commands"][1]["argv"].remove("-DwarningAsError=true"),True)
        exercise("wrong timed wrapper",lambda d:d["receipt"]["commands"][1]["executed_argv"].append("--bad"),True)
        exercise("kernel stdout substitution",lambda d:d["files"].update({d["receipt"]["commands"][2]["stdout"]:b"not replayed\n"}),True)
        exercise("compiler stderr",lambda d:d["files"].update({d["receipt"]["commands"][1]["stderr"]:b"warning\n"}),True)
        exercise("source bytes changed",lambda d:d["files"].update({next(p for p in d["files"] if p.startswith("native/build/") and p.endswith(".lean")):b"import Bad\n"}),True)
        exercise("native companion changed",lambda d:d["files"].update({next(p for p in d["files"] if p.endswith(".olean.private")):b"changed"}),True)
        exercise("unmapped candidate object",lambda d:d["files"].update({"native/build/Unexpected.olean":b"olean-extra"}),True)
        exercise("runtime boundary origin",lambda d:d["receipt"]["external_imports_before"]["Mathlib.Tactic"].update(path="/foreign/Mathlib/Tactic.olean"),True)
        exercise("runtime boundary mutation",lambda d:d["receipt"]["native"][request["modules"][0]["module"]]["imports"]["FormalConjectures.ErdosProblems.\u00ab107\u00bb"]["objects"].update({"bad":fp(b"x")}),True)
        exercise("foreign runtime search root",lambda d:d["receipt"]["native_search_roots"].append("/foreign"),True)
        exercise("archived driver mutation",lambda d:d["files"].update({"provenance/"+ns["PINS"]["driver_path"]:b"changed"}),True)
        exercise("runtime config mutation",lambda d:d["files"].update({"runtime/lakefile.toml":b"changed"}),True)
        def bad_axiom(d):
            c=d["receipt"]["commands"][-2];ms=[json.loads(x) for x in d["files"][c["stdout"]].splitlines()]
            ms[-1]["data"]="'"+request["theorem"]+"' depends on axioms: [sorryAx]"
            d["files"][c["stdout"]]="\n".join(json.dumps(x) for x in ms).encode()
        exercise("unapproved recursive axiom",bad_axiom,True)
        exercise("extra audit message",lambda d:d["files"].update({d["receipt"]["commands"][-2]["stdout"]:d["files"][d["receipt"]["commands"][-2]["stdout"]]*2}),True)
        exercise("path traversal entry",None,True,lambda z:z.writestr("../escape",b"x"))
        exercise("duplicate ZIP entry",None,True,lambda z:z.writestr("receipt.json",b"{}"))
        exercise("unmanifested extra file",None,True,lambda z:z.writestr("extra.txt",b"x"))
        def symlink(z):
            info=zipfile.ZipInfo("evil-link");info.create_system=3;info.external_attr=(0o120777<<16);z.writestr(info,b"/outside")
        exercise("symlink entry",None,True,symlink)
        def collision(z):z.writestr("receipt.json/",b"")
        exercise("file directory collision",None,True,collision)
        exercise("nonempty directory entry",None,True,lambda z:z.writestr("directory/",b"hidden"))
    print(json.dumps({"scope":"SYNTHETIC_PARSER_TESTS_ONLY_NO_LEAN_EVIDENCE","quadrant":q,"passed_count":len(passed),"cases":passed,"reader_identity":fp(payload["reader"].encode())},indent=2))
