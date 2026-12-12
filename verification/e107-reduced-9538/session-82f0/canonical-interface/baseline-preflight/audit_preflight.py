#!/usr/bin/env python3
"""Bounded source-bound discovery audit; no Lean run, object replay, or repository mutation."""
from pathlib import Path
from zipfile import ZipFile
from datetime import datetime, timezone
import hashlib, json, re, argparse

P = Path(__file__).resolve().parent
SESSION = "sess-20261211-2255-82f0"
RUN = 48930296156
JOB = 150490636915
ARTIFACT = 16598232335
WORKER = "3600b977b8e9ca8656fd1f7fe5aff5dff3ced5b1"
HEAD = "b6e1c930043bbd5dbd883a7db46735e5ce6b2135"
DIGEST = "8bb98bb26c1172ad67b59850e8cb1e24e29f6162aaf1e1713f6074382406b545"
ROOT = "_temp/result/"
DRIVER = "math-work/math-work/driver/verification/e107-reduced-9538/session-n2xr/canonical-interface/gate/check.py"

def fp(b):
    return {"bytes":len(b), "sha256":hashlib.sha256(b).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def readjson(path):
    return json.loads(path.read_bytes())
def put(path, b):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(b)
def writejson(path, d):
    put(path, (json.dumps(d,indent=2,ensure_ascii=False)+"\n").encode())

def main():
    zpath=P/"original-failure-48930296156.zip"
    zb=zpath.read_bytes()
    artifact=next(x for x in readjson(P/"github-artifacts.json")["artifacts"] if x["id"]==ARTIFACT)
    assert len(zb)==artifact["size_in_bytes"]==27874962
    assert hashlib.sha256(zb).hexdigest()==DIGEST==artifact["digest"].split(":",1)[1]
    assert artifact["workflow_run"]["id"]==RUN and artifact["workflow_run"]["head_sha"]==WORKER
    jobs=readjson(P/"github-jobs-full.json")
    job=next(x for x in jobs["jobs"] if x["id"]==JOB)
    run=readjson(P/"github-run.json")
    assert job["status"]=="completed" and job["conclusion"]=="failure"
    assert run["id"]==RUN and run["head_sha"]==WORKER and run["conclusion"]=="failure"
    assert job["head_sha"]==WORKER
    head=readjson(P/"github-head-commit-selected.json")
    assert head["sha"]==HEAD
    evidence=[]
    def keep(z, member, rel):
        b=z.read(member);put(P/"raw"/rel,b)
        evidence.append({"member":member,"saved_path":"raw/"+rel,**fp(b)})
        return b
    with ZipFile(zpath) as z:
        assert len(z.namelist())==len(set(z.namelist()))
        summary=json.loads(keep(z,ROOT+"summary.json","summary.json"))
        request_bytes=keep(z,ROOT+"provenance/request.json","request.json")
        request=json.loads(request_bytes)
        driver=keep(z,DRIVER,"check.py")
        workflow=keep(z,ROOT+"provenance/e107-canonical-n2xr.yml","e107-canonical-n2xr.yml")
        assert fp(request_bytes)["sha256"]==summary["request_sha256"]
        assert fp(driver)["sha256"]==summary["driver_sha256"]
        assert fp(workflow)["sha256"]==summary["workflow_sha256"]
        assert summary["driver_checkout_commit"]==WORKER==summary["github_sha"]
        assert int(summary["github_run_id"])==RUN and int(summary["github_run_attempt"])==1
        assert not summary["complete"] and summary["stock_sequence_accepted"]
        assert not summary["strict_native_sequence_accepted"]
        assert not summary["all_990_canonical_leaves_proved"] and not summary["root_problem_proved"]
        assert not summary["publication_performed"]
        stock=[]
        for k in ("root","child","leaf"):
            v=summary["stock"][k]
            b=keep(z,ROOT+"stock/"+k+"/verdict.json","stock-"+k+"-verdict.json")
            d=json.loads(b)
            assert fp(b)["sha256"]==v["verdict_sha256"]
            assert d["ok"] and d["verdict"]=="accepted" and d["errors"]==[]
            assert v["accepted"] and set(v["axioms"])=={"propext","Classical.choice","Quot.sound"}
            cmd=v["command"]; assert cmd["exit_code"]==0 and cmd["completed"]
            rawcmd=json.loads(keep(z,ROOT+"raw/stock-"+k+".json","stock-"+k+".json"))
            assert rawcmd==cmd
            warning_hits=[]
            for stream in ("stdout","stderr","resources"):
                b=keep(z,ROOT+cmd[stream],"stock-"+k+"."+stream)
                assert fp(b)["sha256"]==cmd[stream+"_sha256"]
                if stream!="resources":
                    warning_hits += [line for line in b.decode("utf-8",errors="replace").splitlines()
                                     if re.search(r"warning|module docstring",line,re.I)]
            assert "module docstring" not in d.get("log","")
            stock.append({"id":k,"verdict":d["verdict"],"target":d["target"],"theorem":d["theorem"],
                          "hypotheses":d.get("hypotheses",[]),"seconds":cmd["seconds"],
                          "axioms":v["axioms"],"retained_stream_warning_hits":warning_hits,
                          "verdict_binding":fp(z.read(ROOT+"stock/"+k+"/verdict.json"))})
        assert len(summary["native"])==1
        module,native=next(iter(summary["native"].items()))
        cmd=native["compiler"]
        assert not native["complete"] and cmd["exit_code"]==1 and cmd["completed"]
        assert "-DwarningAsError=true" in cmd["argv"] and "-DautoImplicit=false" in cmd["argv"]
        assert "-DrelaxedAutoImplicit=false" in cmd["argv"] and "-DElab.async=false" in cmd["argv"]
        rawcmd=json.loads(keep(z,ROOT+"raw/"+cmd["label"]+".json","native-root-compiler.json"))
        assert rawcmd==cmd
        streams={}
        for stream in ("stdout","stderr","resources"):
            b=keep(z,ROOT+cmd[stream],"native-root-compiler."+stream)
            assert fp(b)["sha256"]==cmd[stream+"_sha256"]
            streams[stream]=b
        diagnostics=[json.loads(line) for line in streams["stdout"].splitlines() if line.strip()]
        assert len(diagnostics)==1
        diagnostic=diagnostics[0]
        assert diagnostic["severity"]=="error" and diagnostic["kind"]=="linter.style.moduleDocstring"
        assert diagnostic["pos"]["line"]==20 and streams["stderr"]==b""
        sources=[]
        for row in request["stages"]:
            member=ROOT+"inputs/candidates/"+row["path"]
            b=z.read(member);fingerprint=fp(b)
            assert all(fingerprint[k]==row[k] for k in fingerprint)
            text=b.decode(); start=text.index("/-"); end=text.index("-/",start)+2
            assert text.count("/-!")==0 and text[start:start+3]!="/-!"
            sources.append({**row,"member":member,"actual":fingerprint,"module_docstring_count":0,
                            "existing_credit_header":text[start:end],
                            "repair_class":"Convert existing leading credit block to a module docstring; no proof change."})
        code=driver.decode()
        assert '/-! Exact canonical root, real child, and sample-21 leaf contracts. -/' in code
        assert len(request["audit"]["axiom_names"])==7 and len(request["audit"]["examples"])==3
        assert len(summary["commands"])==4
        audit={"module":request["audit"]["module"],"genuine_module_docstring_present":True,
               "axiom_names":request["audit"]["axiom_names"],"literal_examples":3,
               "native_compiler_kernel_pairs_required":4,"reached":False,
               "change_indicated":False}
        archive={"artifact":artifact,"binding":fp(zb),"members":len(z.infolist()),
                 "expanded_bytes":sum(i.file_size for i in z.infolist()),
                 "download_count":1,"objects_extracted":False,
                 "all_member_bytes_reaudited":False}
    ledger=(P/"SWARM_STATE.b6e1c930.md").read_bytes()
    assert fp(ledger)["git_blob"]=="ceda90da0a6e4fb8375fae1ddec54053bf044a4d"
    assert b"2026-12-12T04:26:18Z" in ledger and b"FULL_RECHECK_RUNNING" in ledger
    relevant=ledger.decode().splitlines()
    keep_lines=[{"line":i+1,"text":s} for i,s in enumerate(relevant)
                if any(x in s for x in ("2026-12-12T04:02:01.271Z","2026-12-12T04:20:01Z",
                                        "2026-12-12T04:26:18Z","FULL_RECHECK_RUNNING"))]
    writejson(P/"ledger-relevant.json",keep_lines)
    operations=(P/"operations.CONTROL.4639df0b.json").read_bytes()
    fleet=(P/"fleet.CONTROL.json").read_bytes()
    assert fp(operations)["git_blob"]=="3ad3b1dd9a7bf538ac1be0fcb2603bd03dfbf651"
    assert fp(fleet)["git_blob"]=="e25c4a4e52e82a31bdee050509e23ccf631862fd"
    assert b"2304-n2xr" not in operations and b"e107_canonical_interface" not in operations
    assert readjson(P/"fleet.relevant.json")==[]
    report={
      "session":SESSION,"kind":"READ_ONLY_STALE_PROTOTYPE_FAILURE_PREFLIGHT",
      "review_limits":["No Lean execution, proof edit, Git mutation, claim, filing, or workflow launch.",
        "Authenticates original artifact digest and selected source/request/raw diagnostic/verdict bindings.",
        "Does not rerun the full preterminal auditor or audit every archived object.",
        "Stock acceptance is observed for the exact three candidate bytes; strict native acceptance remains false."],
      "observation_utc":"2026-12-12T05:34:01Z",
      "branch":{"ref":artifact["workflow_run"]["head_branch"],"head":HEAD,
                "committer":head["commit"]["committer"],"ledger_binding":fp(ledger),
                "last_same_scope_ledger_utc":"2026-12-12T04:26:18Z",
                "last_owner":"sess-20261211-2304-n2xr",
                "same_scope_age_seconds_at_observation":4063,
                "head_age_seconds_at_observation":4010,
                "recorded_status":"FULL_RECHECK_RUNNING","actual_status":"COMPLETED_FAILURE"},
      "registries":{"operations":{"head":"4639df0b6193e21da761c1a7437ffc1c2ba4900a",
        "path":"research/agent-operations/CONTROL.json","revision":6462,"binding":fp(operations),
        "matching_related_E107_records":17,"exact_n2xr_or_canonical_interface_record":False},
        "fleet":{"head":"1d608f91f784e14a1c7eed4090067c745a44a67c",
        "path":"research/math-fleet/CONTROL.json","revision":1792,"binding":fp(fleet),
        "matching_E107_or_n2xr_records":0},
        "interpretation":"Fresh same-scope records are absent at these snapshots. Any takeover still requires a new atomic scoped claim and fresh readback."},
      "run":{"id":RUN,"url":run["html_url"],"worker":WORKER,"attempt":1,
             "job_id":JOB,"job_name":job["name"],"started_at":job["started_at"],
             "completed_at":job["completed_at"],"run_updated_at":run["updated_at"],
             "status":job["status"],"conclusion":job["conclusion"],
             "failed_steps":[x for x in job["steps"] if x.get("conclusion")=="failure"]},
      "archive":archive,"scope":summary["scope"],"stock":stock,
      "actual_native_failure":{"module":module,"diagnostics":diagnostics,
          "seconds":cmd["seconds"],"exit_code":cmd["exit_code"],
          "command":cmd,"max_rss_kib":8194140,
          "observed_failure_class":"module documentation linter",
          "no_timeout_or_OOM_diagnosis":True,"raw_stdout":fp(streams["stdout"]),
          "raw_stderr":fp(streams["stderr"]),"raw_resources":fp(streams["resources"]),
          "native_kernel_or_later_native_stage_reached":False},
      "sources":sources,"generated_audit":audit,
      "stock_warning_boundary":"No module-docstring warning in retained stock streams/verdict logs. Child/leaf missing docs are static same-gate risks, not observed native failures.",
      "minimal_takeover_proposal":{
         "scope":"Repair module documentation in only the three canonical-interface prototype headers and complete their unchanged stock/native/type/axiom gate.",
         "sources":[s["source_path"] for s in sources],
         "new_evidence_path":"verification/e107-reduced-9538/session-82f0/canonical-interface/",
         "proof_change":False,"preserve_all_credit_text":True,
         "request_changes":"Rebind only changed candidate fingerprints in a distinct immutable request; preserve all contracts, copied canonical ancestors, strict flags and gates.",
         "driver_change_indicated":False,"claim_required":True,
         "excluded_scopes":["Full 52-file/990-case packet","Upstream publication","Canonical ancestor or checker changes"],
         "next_step":"Fresh ownership read, atomic narrow claim and native readback, then docs-only source review and one source-bound complete retry."},
      "priority_assessment":"Concrete active completion is likely shorter than fresh GPath727 work because all three stock checks accepted and the sole actual native diagnostic is a header-only linter. This is an inference, not a guarantee against later strict diagnostics.",
      "mathematical_scope":{"root":"Conditional four-range reduction over 990 Refuted cases.",
          "child":"Singleton case 21 versus other 255 cases in the first range.",
          "leaf":"Existing unconditional sample case 21 only.",
          "all_990_proved":False,"root_problem_proved":False,"publication_performed":False,
          "separate_full_packet_claim":"e107_canonical_full_990_packet_verification_n2xr",
          "separate_full_packet_run_launched_in_bound_ledger":False},
      "selected_raw_members":evidence
    }
    writejson(P/"preflight-report.json",report)
    files=[p for p in P.iterdir() if p.is_file() and p.name not in {"staging-manifest.json","original-failure-48930296156.zip"}]
    files+=list((P/"raw").rglob("*"))
    writejson(P/"staging-manifest.json",{"session":SESSION,"status":"read_only_no_claim",
        "original_archive":{"path":zpath.name,**fp(zb)},
        "files":[{"path":str(p.relative_to(P)),**fp(p.read_bytes())}for p in sorted(files) if p.is_file()]})
    print(json.dumps({"status":"bounded_audit_passed","report":fp((P/"preflight-report.json").read_bytes()),
        "manifest":fp((P/"staging-manifest.json").read_bytes()),
        "raw_members_saved":len(evidence),"stock_acceptances":3,"actual_native_errors":1,
        "proof_changes":0,"claims":0},indent=2))
if __name__=="__main__":main()

