#!/usr/bin/env python3
"""Authenticate completed row artifacts; never execute Lean or modify repository refs."""
import hashlib, json, re, zipfile
from pathlib import Path, PurePosixPath
ROOT=Path(__file__).resolve().parent
EXTERNAL=json.loads((ROOT/"external-authenticated.json").read_text())
ALLOWED={"propext","Classical.choice","Quot.sound"}
REPORTS={}
def digest(data):
 return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()}
def require(value,message):
 if not value: raise RuntimeError(message)
def same(data,record):
 d=digest(data)
 return all(d[k]==record[k] for k in ["bytes","sha256","git_blob"] if k in record)
def put(path,data):
 path.parent.mkdir(parents=True,exist_ok=True)
 if path.exists(): require(path.read_bytes()==data,"refuse changed output "+str(path))
 else: path.write_bytes(data)
def js(value): return (json.dumps(value,indent=2,sort_keys=True)+"\n").encode()
for key,ext in EXTERNAL["rows"].items():
 row=int(key); root=ROOT/("row"+key)
 artifact=ext["artifacts"]["artifacts"][0]
 archive=ROOT/("row"+key+".zip"); raw=archive.read_bytes()
 require(len(raw)==artifact["size_in_bytes"] and hashlib.sha256(raw).hexdigest()==artifact["digest"].split(":")[1],"full ZIP digest")
 require(ext["run"]["head_sha"]==EXTERNAL["control_commit"] and ext["run"]["conclusion"]=="success","run origin")
 require(artifact["workflow_run"]["id"]==ext["run"]["id"] and artifact["workflow_run"]["head_sha"]==EXTERNAL["control_commit"],"artifact origin")
 z=zipfile.ZipFile(archive); names=z.namelist()
 require(len(set(names))==len(names),"unique ZIP paths")
 require(all(not PurePosixPath(n).is_absolute() and ".." not in PurePosixPath(n).parts and "\\" not in n for n in names),"safe ZIP paths")
 require(all((i.external_attr>>16)&0o170000 != 0o120000 for i in z.infolist()),"no ZIP symlinks")
 require(sum(i.file_size for i in z.infolist())<100*1024*1024,"bounded archive")
 # Reading every member checks CRC as well as the independent complete SHA256 inventory.
 members={n:digest(z.read(n)) for n in names if not n.endswith("/")}
 def read(n): return z.read(n)
 def obj(n): return json.loads(read(n))
 result=obj("verification/result.json"); pipeline=obj("pipeline-result.json")
 manifest=obj("source-manifest.json"); input_binding=obj("input-binding.json")
 require(pipeline==ext["result"] and result["status"]=="passed","pipeline and inner verdict")
 require(hashlib.sha256(read("verification/result.json")).hexdigest()==pipeline["canonical_result_sha256"],"inner result hash")
 require(hashlib.sha256(read("source-manifest.json")).hexdigest()==pipeline["source_manifest_sha256"]==result["source_manifest_sha256"],"manifest hash")
 require(manifest==obj("verification/source-manifest.json"),"verifier manifest snapshot")
 require(manifest["claim_commit"]==EXTERNAL["claim_commit"] and manifest["generation_control_commit"]==EXTERNAL["control_commit"] and manifest["source_commit"] is None,"honest generated source provenance")
 require(input_binding["control_commit"]==EXTERNAL["control_commit"] and input_binding["claim_commit"]==EXTERNAL["claim_commit"],"actual input provenance")
 require(input_binding["original_row"]==pipeline["row"],"exact original row")
 # All text and source transport hashes were independently authenticated from the GitHub job logs.
 for name,record in ext["fileIndex"].items():
  require(name in members and same(read(name),record),"exact log-exported text "+name)
  text=read(name).decode("utf-8")
  require(text.encode()==read(name),"UTF8 exact round trip")
  put(root/"authenticated-files"/name,read(name))
 for name,record in ext["sourceIndex"].items():
  require(name in members and same(read(name),record),"exact source chunk "+name)
  put(root/"proof"/name.removeprefix("proof-source/"),read(name))
 # Every event-bound owned support/workflow file agrees with the approved package.
 for spec in ext["template_package"]["replacements"]:
  basename=spec["path"].rsplit("/",1)[1]
  path="workflow.yml" if spec["path"].startswith(".github/") else "support/"+basename
  require(same(read(path),spec),"approved support "+path)
 require(digest(read("support/claim.json"))["git_blob"]==ext["template_package"]["claim_file"]["blob"],"original claim bytes")
 for entry in input_binding["support"]:
  require(same(read("support/"+entry["path"]),entry),"all copied support bytes")
 for entry in input_binding["event_git_source_bindings"]:
  path="workflow.yml" if entry["path"].startswith(".github/") else "support/"+entry["path"].split("/row"+key+"/",1)[1]
  require(same(read(path),entry),"event Git support binding")
 # Original and generated sources were preserved before, during and after the fresh gate.
 for item in manifest["sources"]+manifest["inputs"]:
  require(same(read("proof-source/"+item["path"]),item),"proof source")
  require(same(read("verification/project/"+item["path"]),item),"fresh verification source")
 require(result["sources_before"]==result["sources_after"]==result["snapshot_sources_after"],"source snapshots unchanged")
 for item in result["sources_before"]:
  require(same(read("verification/project/"+item["path"]),item),"snapshot binding")
  if "source_audit" in item:
   require(item["source_audit"]["disallowed_tokens"]==[] and item["source_audit"]["strict_options_preserved"],"source audit")
 require(result["runner_sha256"]==digest(read("support/verify.py"))["sha256"]=="d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044","unchanged verifier")
 streams=0; bootstrap=obj("bootstrap-receipts/commands.json"); commands=obj("verification/commands.json")
 for directory,records in [("bootstrap-receipts",bootstrap),("verification",commands)]:
  for index,c in enumerate(records):
   require(c["index"]==index and c["exit_code"]==0 and c["status"]=="passed" and c["failure_reason"] is None,"actual successful command")
   require(c["rss_limit_mib"]==3500 and c["peak_sampled_group_rss_bytes"]<=3500*1024*1024,"actual RSS limit")
   require(c["elapsed_seconds"]<=c["timeout_seconds"]+2,"actual wall limit")
   for field in ["stdout","stderr","resources"]:
    spec=c[field]; require(same(read(directory+"/"+spec["path"]),spec),"actual command stream"); streams+=1
 require(len(commands)==2*len(manifest["sources"])+3==pipeline["commands_passed"]==result["commands_total"]==result["commands_passed"],"complete command count")
 strict=["--trust=0","-j1","-DElab.async=false","-DwarningAsError=true","-M3500"]
 require(commands[0]["argv"][1:]==["--version"] and read("verification/"+commands[0]["stdout"]["path"]).decode().strip()==result["compiler_version"],"actual version")
 def check_pair(c,k,path,module,audit=False):
  require(Path(c["argv"][0]).name=="lean" and c["argv"][1:]==strict+["-o",str(PurePosixPath(path).with_suffix(".olean")),path],"exact strict compiler command")
  require(Path(k["argv"][0]).name=="leanchecker" and k["argv"][1:]==["--verbose",module],"separate actual target kernel")
  require(c["timeout_seconds"]==k["timeout_seconds"]==300,"unchanged proof time bounds")
  require(read("verification/"+c["stderr"]["path"])==b"" and read("verification/"+k["stderr"]["path"])==b"","clean diagnostics")
  if not audit: require(read("verification/"+c["stdout"]["path"])==b"","quiet strict source compile")
  require(read("verification/"+k["stdout"]["path"]).decode().strip()=="replaying "+module,"actual module replay marker")
 for i,s in enumerate(manifest["sources"]): check_pair(commands[1+2*i],commands[2+2*i],s["path"],s["module"])
 check_pair(commands[-2],commands[-1],"VerificationAxiomAudit.lean","VerificationAxiomAudit",True)
 expected=manifest["axiom_targets"]; require(len(set(expected))==len(expected),"distinct named targets")
 parsed=[]
 for line in read("verification/"+commands[-2]["stdout"]["path"]).decode().splitlines():
  if not line.strip(): continue
  match=re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]*)\]",line)
  if match: declaration=match[1]; axioms=[x.strip() for x in match[2].split(",") if x.strip()]
  else:
   match=re.fullmatch(r"'([^']+)' does not depend on any axioms",line)
   require(match is not None,"unrecognized actual axiom diagnostic")
   declaration=match[1]; axioms=[]
  require(set(axioms)<=ALLOWED,"unapproved actual axiom")
  parsed.append({"declaration":declaration,"axioms":axioms})
 require(parsed==result["axiom_reports"] and [p["declaration"] for p in parsed]==expected and len(parsed)==pipeline["axiom_reports"],"complete exact actual axiom reports")
 require(len(result["objects"])==len(manifest["sources"])+1,"native object count")
 for native in result["objects"]: require(same(read("verification/project/"+native["path"]),native),"actual native object hash")
 require(same(read("verification/project/VerificationAxiomAudit.lean"),result["axiom_audit_source"]),"actual axiom audit source")
 runtime=obj("runtime-manifest.json")
 require(read("runtime-manifest.json")==read("verification/runtime-manifest.json"),"runtime manifest copy")
 require(digest(read("runtime-manifest.json"))["sha256"]==result["runtime_manifest_sha256"],"runtime manifest hash")
 for check in [pipeline["runtime_checked_before_generation"],result["runtime_before"],result["runtime_after"]]:
  require(check["status"]=="passed" and check["compiler_commit"]=="819816b2e0a3bf405af45ae5c7af2491d8f5bee6" and check["release_sha256"]=="890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235","genuine runtime receipt")
  require(check["files_and_symlinks"]==len(runtime["files"]) and check["regular_file_bytes"]==sum(f.get("bytes",0) for f in runtime["files"]),"complete recorded runtime inventory")
 generated=obj("bootstrap/row"+key+"-generated-manifest.json")
 require(generated["original_manifest_index"]==row and generated["segments"]==pipeline["segments"] and generated["original_position"]==pipeline["row"]["original_index"],"actual generated row shape")
 require(generated["encoded_actions"]==ext["template_package"]["row_binding"]["encoded_actions"] and generated["segment_fuel"]==32,"actual count and fuel")
 require(pipeline["whole_H3_proved"] is False and pipeline["stock_verdict"] is None and result["stock_checker_verdict"] is None,"scope remains finite row")
 report={"schema_version":1,"session_id":"sess-20261214-0606-b3e8","status":"AUTHENTICATED_COMPLETED_EXACT_ROW","row":row,
 "run_id":ext["run"]["id"],"job_id":ext["jobs"]["jobs"][0]["id"],"control_commit":EXTERNAL["control_commit"],"claim_commit":EXTERNAL["claim_commit"],
 "artifact":{"id":artifact["id"],"name":artifact["name"],"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"full_zip_downloaded_and_independently_hashed":True},
 "all_zip_members_read_crc_checked_and_hashed":len(members),"uncompressed_member_bytes":sum(d["bytes"] for d in members.values()),
 "actual_compiler_commands":len(manifest["sources"])+1,"actual_target_kernel_replays":len(manifest["sources"])+1,
 "proof_commands":len(commands),"bootstrap_commands":len(bootstrap),"command_streams_authenticated":streams,"axiom_reports":len(parsed),"native_objects_hashed":len(result["objects"]),
 "segments":pipeline["segments"],"new_row_proof_sources":len(generated["files"]),"literal_contract_sources":1,
 "export_text_files":len(ext["fileIndex"]),"export_source_files":len(ext["sourceIndex"]),"runtime_manifest_sha256":result["runtime_manifest_sha256"],
 "canonical_result":digest(read("verification/result.json")),"source_manifest":digest(read("source-manifest.json")),
 "max_proof_group_rss_bytes":max(c["peak_sampled_group_rss_bytes"] for c in commands),"sum_proof_command_seconds":sum(c["elapsed_seconds"] for c in commands),
 "full_release_binary_archive_independently_redownloaded_by_reviewer":False,"review_performs_new_Lean_execution":False,"whole_H3_proved":False,"stock_verdict":None,
 "integration":{"import":"lemmas.E1052SessionB3e8.Row"+key+".Final","position":"E1052SessionB3e8.Row"+key+".position","accepted":"E1052SessionB3e8.Row"+key+".accepted","closed":"E1052SessionB3e8.Row"+key+".closed"}}
 put(root/"member-inventory.json",js(members)); put(root/"archive-authentication.json",js(report)); REPORTS[key]=report
print(json.dumps(REPORTS,indent=2,sort_keys=True))
