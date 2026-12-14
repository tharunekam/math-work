#!/usr/bin/env python3
"""Deterministic source overlay for the exact conditional complete D2 donor proof.

Session sess-20261214-0605-46fb. This driver keeps the reviewed bulk generator,
rational encoder, and independent matrix checker byte-identical. It generates
ordinary leaf proofs and semantic branch cores; it makes no Lean verdict.
Original framework: W9061604/W160/W17/@AmfixXx/@sanchan; Compact semantics:
session82f0; dimension14: session1a4f. Transport/shard execution is separate.
"""
from pathlib import Path
from hashlib import sha1,sha256
import argparse
import gzip
import importlib.util
import io
import json
import math
import sys
import tarfile
import time

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
CONTROL="verification/erdos128/session-46fb/shards/full-d2"
GENERATOR_SHA="5903b6d638921b00de94a6c150d91f8afc8cfaa387c50d7c4ebca80c4d936e2d"
CONFIG_SHA="4765ccd9494c439a4fcd93be75b7523c16f59b098a93a56fca4021031ef0a38c"
PACKET_SHA="ca9e3d85f17b712eb56b81abf87957a4c91475f86789dcc8daba40faa1f3826b"
REPLAY_SHA="6f26c3951441e7234a976c16521ec523ff03473fa1f523dbcb683f099159f7ea"
ROOT_SEED=[]
STEM="E128Session46fb.D2Full"
GROUP_SIZE=32
SHARDS=24

raw=(HERE/"generate_bulk.py").read_bytes()
if sha256(raw).hexdigest()!=GENERATOR_SHA:
    raise ValueError("pinned bulk generator changed")
spec=importlib.util.spec_from_file_location("verified_bulk_planning_dependency",HERE/"generate_bulk.py")
g=importlib.util.module_from_spec(spec)
spec.loader.exec_module(g)


def shared_modules(common):
    rows=[{"module":"E128Session46fb."+name,"path":"lemmas/E128Session46fb/"+name+".lean"}
          for name in ("Reflection","D2Domain","D2Assemble")]
    rows.append({"module":common,"path":"lemmas/"+common.replace(".","/")+".lean"})
    return rows


def shared_names(common):
    out=["E128Session46fb.Reflection."+x for x in g.SOURCE_NAMES]
    out+=["E128Session46fb.D2Domain."+x for x in g.DOMAIN_NAMES]
    out+=["E128Session46fb.D2Assemble.system_ext","E128Session46fb.D2Assemble.split_sound",common+".adjacency_match"]
    return out


def leaf_names(module):
    return [module+"."+x for x in ("rows_match","betas_match","system_match","literal_checked","checked","sound")]


def weight_bits(data):
    values=[data["den"]]
    values += [q for _,_,q in data["products"]]
    values += [q for _,q in data["squares"]]
    for half in data["halves"]:
        values.append(half["weight"])
        for part in ("low","high"):
            dual=half[part]
            values.extend((dual["den"],dual["mass"]))
            values.extend(q for _,q in dual["terms"])
    return sum(max(1,abs(x).bit_length()) for x in values)


def leaf_metadata(info,data):
    dual_terms=sum(len(h[p]["terms"]) for h in data["halves"] for p in ("low","high"))
    products,halves,squares=map(len,(data["products"],data["halves"],data["squares"]))
    product_work=sum(1+i+j for i,j,_ in data["products"])
    bits=weight_bits(data)
    proxy=196*(product_work+28*squares+42*halves)+14*len(data["rows"])*dual_terms+bits
    return {"leaf_id":info["id"],"module":info["module"],"path":"lemmas/"+info["module"].replace(".","/")+".lean",
            "rows":len(data["rows"]),"depth":len(info["path"]),"products":products,"halves":halves,"squares":squares,
            "dual_terms":dual_terms,"integer_weight_bits":bits,"product_index_work":product_work,
            "structural_cost_proxy":proxy,"max_row_scale":data["max_row_scale"],"den_digits":data["den_digits"],
            "signed_path":g.canonical([[list(a),str(b)] for a,b in info["path"]]),
            "certificate_sha256":g.digest(g.canonical(info["node"]).encode()),
            "canonical_integer_data_sha256":g.digest(g.canonical(data).encode()),
            "theorems":leaf_names(info["module"])}


def assign_shards(metadata):
    result=[{"id":f"s{i:02d}","leaf_ids":[],"structural_cost_proxy":0} for i in range(SHARDS)]
    for item in sorted(metadata,key=lambda x:(-x["structural_cost_proxy"],x["leaf_id"])):
        shard=min(result,key=lambda x:(x["structural_cost_proxy"],len(x["leaf_ids"]),x["id"]))
        shard["leaf_ids"].append(item["leaf_id"])
        shard["structural_cost_proxy"]+=item["structural_cost_proxy"]
    for shard in result:
        shard["leaf_ids"].sort()
    g.require(sorted(i for s in result for i in s["leaf_ids"])==list(range(1272)),"shard coverage")
    return result


def shard_contract(ids,metadata,rows_by_id,e):
    imports=[metadata[i]["module"] for i in ids]
    lines=[*(f"import {m}" for m in imports),"",
           "/- Independent literal leaf endpoints. All base and signed path rows remain premises.",
           "Session sess-20261214-0605-46fb. No full donor theorem is asserted. -/",
           "set_option autoImplicit false","namespace E128Expected46fb",
           "open scoped BigOperators","universe u",
           "def tab {α : Type u} (xs : List α) : Fin xs.length → α := fun i => xs.get i",""]
    names=[]
    for i in ids:
        rows=rows_by_id[i]
        r=len(rows);module=metadata[i]["module"];tag=f"{i:04d}"
        names.append("E128Expected46fb.full_d2_cell"+tag+"_type")
        lines += [f"def expectedRows{tag} : Fin {r} → Fin 14 → ℤ := "+e.table(x["row"] for x in rows),
                  f"def expectedBeta{tag} : Fin {r} → ℤ := "+e.tab(e.z(x["beta"]) for x in rows),"",
                  f"theorem full_d2_cell{tag}_type (w : Fin 14 → ℝ) (hw : ∀ i, 0 ≤ w i)",
                  f"    (hs : ∀ k : Fin {r}, 0 ≤ ∑ i : Fin 14,",
                  f"      (((40 * expectedRows{tag} k i - expectedBeta{tag} k : ℤ) : ℝ) * w i)) :",
                  "    ∃ t : Fin 14 → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧",
                  "      (∑ i, t i) = (∑ i, w i) / 2 ∧",
                  "      W160Interpolation.edge (W9061604VegaDonors.donorRel true) t t ≤",
                  "        (∑ i, w i)^2 / 25 := by",
                  f"  have hsys : {module}.system.Holds w := by",
                  f"    rw [← {module}.system_match]",
                  "    exact hs",
                  f"  obtain ⟨t, ht, hm, he⟩ := {module}.sound w hw hsys",
                  "  refine ⟨t, ht, hm, ?_⟩",
                  "  rw [E128Session46fb.D2Domain.energy_eq_original] at he",
                  "  exact he",""]
    lines += ["end E128Expected46fb",""]
    return "\n".join(lines),names


def request(modules,names,contract_path,contract_names,imports,data):
    return {"schema_version":1,"mode":"support_lemma","dependency_profile":g.PROFILE,
            "scope":"Exact leaf cores of the complete oriented D2 packet; no single leaf proves the donor.",
            "modules":modules,"theorems":names,"contract_path":contract_path,"contract_imports":imports,
            "contract_theorems":contract_names,"data":data,
            "compile_timeout_seconds":1200,"kernel_timeout_seconds":900,"total_timeout_seconds":14400}


def tar_archive(path,files):
    with path.open("wb") as output:
        with gzip.GzipFile(fileobj=output,mode="wb",filename="",mtime=0,compresslevel=9) as zipped:
            with tarfile.open(fileobj=zipped,mode="w|",format=tarfile.USTAR_FORMAT) as archive:
                for relative in sorted(files):
                    raw=files[relative]
                    info=tarfile.TarInfo(relative)
                    info.size=len(raw);info.mode=0o644;info.uid=0;info.gid=0
                    info.uname="";info.gname="";info.mtime=0
                    archive.addfile(info,io.BytesIO(raw))


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--repository",type=Path,required=True)
    cli.add_argument("--config",type=Path,required=True)
    cli.add_argument("--result-source",type=Path,required=True)
    cli.add_argument("--result-sha256",required=True)
    cli.add_argument("--output",type=Path,required=True)
    args=cli.parse_args()
    repo=args.repository.resolve();out=args.output.resolve()
    g.require(out.is_relative_to(HERE) and not out.exists(),"fresh owned archive directory required")
    config_raw=args.config.read_bytes()
    g.require(g.digest(config_raw)==CONFIG_SHA,"exact complete baseline config required")
    cfg=g.decode(config_raw)
    g.require(set(cfg)=={"kind","source_commit","packet_path","packet_git_blob","packet_sha256",
                        "audit_path","audit_git_blob","audit_sha256"} and cfg["kind"]=="full_packet",
              "full packet/audit config schema")
    packet_raw=g.immutable_file(repo,cfg["source_commit"],cfg["packet_path"],cfg["packet_git_blob"],cfg["packet_sha256"])
    replay_raw=g.immutable_file(repo,cfg["source_commit"],cfg["audit_path"],cfg["audit_git_blob"],cfg["audit_sha256"])
    g.require(g.digest(packet_raw)==PACKET_SHA and g.digest(replay_raw)==REPLAY_SHA,"full input digest differs")
    packet,replay=g.decode(packet_raw),g.decode(replay_raw)
    e=g.load_pinned(repo,g.EMITTER,g.EMITTER_SHA,"full_d2_reviewed_encoder")
    v=g.load_pinned(repo,g.VERIFIER,g.VERIFIER_SHA,"full_d2_matrix_checker")
    sources=v.source_snapshots()
    g.require(e.DOMAIN==v.DOMAIN and e.BASELINE_SOURCES==v.SOURCE_HASHES and e.base_rows()==v.base_rows(),
              "encoder/checker domain changed")
    print(g.canonical({"phase":"full_packet_independent_replay","leaves_expected":1272}),flush=True)
    verified=v.verify_packet(packet)
    for key in ("domain","binding","status","oriented_domain_covered","split_nodes","open_frontier",
                "open_frontier_count","totals","leaf_details","source_bindings"):
        g.require(replay.get(key)==verified[key],"committed complete audit differs from exact replay: "+key)
    g.require(replay.get("reviewer_sha256")==g.VERIFIER_SHA and verified["oriented_domain_covered"]
              and verified["open_frontier_count"]==0,"full oriented exact coverage is missing")
    seed=();tree=packet["tree"];evidence={"seed_steps":[]}
    root_node,leaves,branches=g.tree_shape(tree,seed,v,1272)
    g.require(len(leaves)==1272 and len(branches)==1271,"exact full-root shape differs")
    result_raw=args.result_source.read_bytes()
    g.require(g.HEX64.fullmatch(args.result_sha256) and g.digest(result_raw)==args.result_sha256,
              "independently supplied Result source differs")
    common,root,result=STEM+"Common",STEM+"Root",STEM+"Result"
    g.assign_systems(root_node,common+".seedSystem",e)
    lean={common:g.emit_common(common,seed,evidence["seed_steps"],e)}
    base=e.base_rows();metadata=[];rows_by_id=[]
    print(g.canonical({"phase":"full_d2_authenticated","leaves":1272,"branches":1271,"shards":SHARDS}),flush=True)
    for info in leaves:
        info["module"]=STEM+f"Leaf{info['id']:04d}"
        info["theorem"]=info["module"]+".sound"
        data=e.encode_leaf(info["node"],base+list(info["path"]),e.adjacency())
        g.require(data["original_rows"]==[[list(a),str(b)] for a,b in base+list(info["path"])],
                  "encoded full path changed")
        lean[info["module"]]=g.emit_leaf(info["module"],common,seed,info,data,e)
        metadata.append(leaf_metadata(info,data));rows_by_id.append(data["rows"])
        if len(metadata)%32==0:
            print(g.canonical({"phase":"full_d2_exact_integer_leaves","leaves":len(metadata)}),flush=True)
    lean.update(g.emit_groups(STEM,common,seed,branches,GROUP_SIZE,e))
    root_lines=g.header(root,[root_node["module"]])+["",
        f"theorem core : ∀ w : W, (∀ i, 0 ≤ w i) → {common}.seedSystem.Holds w →",
        "    Good E128Session46fb.D2Domain.graph w :=","  "+root_node["theorem"],"",f"end {root}",""]
    lean[root]="\n".join(root_lines)
    lean[result]=result_raw.decode()
    g.require(len(lean)==1315,"module count differs")
    files={};file_metadata={}
    def add(path,content,extra=None):
        g.require(path not in files,"duplicate overlay path")
        raw=content if type(content) is bytes else content.encode()
        if path.endswith(".lean"):
            g.require(len(raw)<=524288,"individual Lean source exceeds reviewed bound")
        files[path]=raw;file_metadata[path]=extra or {}
    def jadd(path,value):
        add(path,json.dumps(value,indent=2,sort_keys=True)+"\n")
    ordered=[]
    for module,text in lean.items():
        path="lemmas/"+module.replace(".","/")+".lean"
        row={"module":module}
        if module==common: row["kind"]="common"
        elif module==root: row["kind"]="root"
        elif module==result: row["kind"]="result"
        elif "Leaf" in module:
            row.update(kind="leaf",leaf_id=int(module.rsplit("Leaf",1)[1]))
        else:
            row.update(kind="group",group_id=int(module.rsplit("Group",1)[1]))
        add(path,text,row);ordered.append(dict(row,path=path))
    g.require(sum(len(x) for p,x in files.items() if p.endswith(".lean"))<=g.MAX_BYTES,
              "aggregate Lean byte bound")
    for item in metadata:
        raw=files[item["path"]]
        item["source_bytes"]=len(raw);item["source_sha256"]=g.digest(raw);item["source_git_blob"]=g.git_digest(raw)
    shards=assign_shards(metadata)
    evidence_paths=[CONTROL+"/generated/"+name for name in
                    ("input-config.json","complete-packet.json","exact-replay.json",
                     "leaf-metadata.json","generation-receipt.json")]
    common_modules=shared_modules(common);common_names=shared_names(common)
    for shard in shards:
        sid=shard["id"];ids=shard["leaf_ids"]
        guard,names=shard_contract(ids,metadata,rows_by_id,e)
        contract=CONTROL+"/contracts/"+sid+".lean"
        spec_path=CONTROL+"/specs/"+sid+".json"
        modules=common_modules+[{"module":metadata[i]["module"],"path":metadata[i]["path"]} for i in ids]
        targets=common_names+[name for i in ids for name in metadata[i]["theorems"]]
        add(contract,guard)
        jadd(spec_path,request(modules,targets,contract,names,[metadata[i]["module"] for i in ids],evidence_paths))
        shard.update(spec_path=spec_path,contract_path=contract,
                     leaf_modules=[metadata[i]["module"] for i in ids],
                     contract_theorems=names,
                     leaf_source_bytes=sum(metadata[i]["source_bytes"] for i in ids))
    assembly_contract=CONTROL+"/contracts/assembly.lean"
    assembly_spec=CONTROL+"/specs/assembly.json"
    sys.path.insert(0,str(repo/(g.PREFIX+"/harness")))
    from contracts import endpoint_contract
    final_contract,final_names=endpoint_contract([result],result+".donor",result+".rows","explicit_rows")
    add(assembly_contract,final_contract)
    final_modules=shared_modules(common)[:-1]+[
        {"module":x["module"],"path":x["path"]} for x in ordered if x["module"]!=result]
    final_modules += [{"module":"E128Session46fb.TwoRows","path":"lemmas/E128Session46fb/TwoRows.lean"},
                      {"module":result,"path":"lemmas/"+result.replace(".","/")+".lean"}]
    final_targets=common_names+[info["theorem"] for info in branches]+[root+".core",
        "E128Session46fb.TwoRows.literalCoreRows","E128Session46fb.TwoRows.literalCoreRow_of_sparse",
        result+".donor",result+".rows"]
    final_request=request(final_modules,final_targets,assembly_contract,final_names,[result],
                          evidence_paths+[assembly_contract])
    final_request.update(mode="full_d2_endpoint",donor_theorem=result+".donor",
                         transfer_theorem=result+".rows",transfer_selector="explicit_rows",
                         scope="Full original 2/5 D2 donor and rows1/4; no registered H2/E128 stock verdict.")
    jadd(assembly_spec,final_request)
    add(CONTROL+"/generated/input-config.json",config_raw)
    add(CONTROL+"/generated/complete-packet.json",packet_raw)
    add(CONTROL+"/generated/exact-replay.json",replay_raw)
    jadd(CONTROL+"/generated/leaf-metadata.json",metadata)
    receipt={"session_id":g.SESSION,"scope":"full_d2_core","seed_path":ROOT_SEED,
             "seed_steps":evidence["seed_steps"],"domain_binding":v.BINDING,
             "input_binding":cfg,"complete_packet_sha256":PACKET_SHA,
             "independent_exact_replay_sha256":REPLAY_SHA,"bulk_generator_sha256":GENERATOR_SHA,
             "planner_sha256":g.digest(Path(__file__).read_bytes()),"encoder_sha256":g.EMITTER_SHA,
             "matrix_checker_sha256":g.VERIFIER_SHA,"search_source_bindings":sources,
             "required_assemble_sha256":g.ASSEMBLE_SHA,"leaf_count":1272,"branch_count":1271,"group_count":40,
             "total_products":sum(x["products"] for x in metadata),
             "total_halves":sum(x["halves"] for x in metadata),"total_squares":sum(x["squares"] for x in metadata),
             "integer_matrix_entries_rechecked":1272*196,
             "integer_conversion_uses_unchanged_reviewed_encoder":True,
             "independent_matrix_replay_repeated":True,
             "independent_matrix_replay_receipt_authenticated":True,
             "cost_proxy":"196*(sum(1+i+j over products)+28*squares+42*halves)+14*rows*dual_terms+integer_weight_bits",
             "cost_proxy_is_not_runtime_prediction":True,
             "shard_algorithm":"descending proxy, ascending leaf_id; least(total proxy, current leaf count, shard id)",
             "shards":shards,"ordered_modules":ordered,
             "root_core":root+".core","root_system":common+".seedSystem",
             "donor_theorem":result+".donor","transfer_theorem":result+".rows",
             "result_sha256":args.result_sha256,"numerical_full_oriented_coverage":True,
             "assembly_spec_path":assembly_spec,"assembly_contract_path":assembly_contract,
             "generated_modules_Lean_checked":False,"full_oriented_root_proved":False,
             "full_D2_donor_proved":False,"registered_stock_verdict":None}
    jadd(CONTROL+"/generated/generation-receipt.json",receipt)
    # Source gating uses the unchanged harness and the precise import order.
    sys.path.insert(0,str(repo/(g.PREFIX+"/harness")))
    from schema import source_gate,borrowed_dependencies,build_contract
    borrowed,fixed=borrowed_dependencies({"dependency_profile":g.PROFILE})
    available={"Interpolation","W160Mask","SupportLift","VegaDonors"}|{x["module"] for x in borrowed}
    available.update(x["module"] for x in shared_modules(common)[:-1])
    for item in ordered:
        if item["module"]==result:
            available.add("E128Session46fb.TwoRows")
        source_gate(files[item["path"]],available,item["module"])
        available.add(item["module"])
    for shard in shards:
        spec_obj=g.decode(files[shard["spec_path"]])
        raw_guard=files[shard["contract_path"]]
        source_gate(raw_guard,available,shard["contract_path"])
        build_contract(spec_obj,raw_guard.decode())
    final_spec_obj=g.decode(files[assembly_spec])
    source_gate(files[assembly_contract],available,assembly_contract)
    build_contract(final_spec_obj,files[assembly_contract].decode())
    jadd(CONTROL+"/generated/source-gate-receipt.json",
         {"scope":"full_d2_core","status":"source_and_contract_schema_gates_passed",
          "modules":1315,"shard_contracts":24,"assembly_contracts":1,
          "Lean_execution":False,"full_D2_donor_proved":False})
    out.mkdir(parents=True)
    archive=out/"full-d2-source.tar.gz"
    tar_archive(archive,files)
    archive_raw=archive.read_bytes()
    rows=[]
    for path in sorted(files):
        raw=files[path]
        rows.append({"path":path,"bytes":len(raw),"sha256":g.digest(raw),"git_blob":g.git_digest(raw),**file_metadata[path]})
    manifest={"schema":"E128_D2_FULL_SOURCE_ARCHIVE_V1","session_id":g.SESSION,
              "scope":"full_d2_core","seed_path":ROOT_SEED,"domain_binding":v.BINDING,
              "leaf_count":1272,"branch_count":1271,"group_count":40,
              "archive":{"path":CONTROL+"/source/full-d2-source.tar.gz","bytes":len(archive_raw),
                         "sha256":g.digest(archive_raw),"git_blob":g.git_digest(archive_raw)},
              "files":rows,"ordered_modules":ordered,"shards":shards,
              "common_modules":common_modules,"common_theorems":common_names,
              "leaf_audit_suffixes":["rows_match","betas_match","system_match","literal_checked","checked","sound"],
              "assembly_spec_path":assembly_spec,"assembly_contract_path":assembly_contract,
              "assembly_theorems":final_targets,"assembly_contract_theorems":final_names,
              "planner_sha256":g.digest(Path(__file__).read_bytes()),"bulk_generator_sha256":GENERATOR_SHA,
              "complete_packet_sha256":PACKET_SHA,"independent_exact_replay_sha256":REPLAY_SHA,
              "Lean_acceptance":False,"full_D2_donor_proved":False}
    (out/"full-d2-manifest.json").write_text(json.dumps(manifest,indent=2,sort_keys=True)+"\n")
    print(g.canonical({"status":"FULL_D2_SOURCE_OVERLAY_GENERATED_NOT_LEAN_CHECKED",
                       "files":len(files),"generated_modules":1315,"shards":24,
                       "archive_bytes":len(archive_raw),"archive_sha256":manifest["archive"]["sha256"],
                       "archive_git_blob":manifest["archive"]["git_blob"],
                       "manifest_sha256":g.digest((out/"full-d2-manifest.json").read_bytes()),
                       "leaf_distribution":[len(x["leaf_ids"]) for x in shards],
                       "Lean_acceptance":False,"full_D2_donor_proved":False}),flush=True)


if __name__=="__main__":
    main()
