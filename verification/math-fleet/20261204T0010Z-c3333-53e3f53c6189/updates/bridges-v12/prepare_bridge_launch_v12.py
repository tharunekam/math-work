#!/usr/bin/env python3
"""Preflight the final normalization repair against the genuine 17/183 predecessor and stage its text-only launch."""
import argparse
import importlib.util
import json
from pathlib import Path, PurePosixPath
import re
import sys
from tempfile import TemporaryDirectory
from prepare_bridge_update import ROOT, PREFIX, encoded, frozen, meta

sys.dont_write_bytecode=True
PACKET="hosted-lean-bridges-v12"
SOURCE="c3333-pattern-final-normalization-repair-v1"
SOURCE_PIN="69ca3fd1e5546b542ffe5849c90d23e5946f0545904120497966221845940846"
FINAL_PIN="93baef25b12e1a6394864564018dc7a781a7f710bd9488738538f468bfc3161b"
PRIOR_RAW="de654b5e69df6bead5c979a0dbae24984c6cc3df2300f399a8534c3b8dedce69"
PACKET_PIN="711d6cc9e710f3e6d95acb84672e18b3908b10d525ed326bda608fb2936965fb"
WORKFLOW=".github/workflows/c3333-independent-bridges.yml"
BUILDER="prepare_bridge_launch_v12.py"
RESULT="prepare_repaired_modular_v12_completed_results.py"
CLOSING="V12-CLOSING-REVIEW.json"
CHECKER_PIN="b01b33fcd4aefe87e815acc11b62f0d8e5cd7d657d668cafdefe07375178b908"
RESULT_PIN="0f4c659dba03d72eb2e780f6d9f2cf523731471e8cd5a66c1490ce5ca24fc70d"


def main():
    if not __debug__:raise SystemExit("Launch preflight requires Python assertions enabled")
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--parent",required=True)
    cli.add_argument("--packet-manifest-sha256",required=True)
    cli.add_argument("--check-only",action="store_true")
    args=cli.parse_args()
    assert re.fullmatch(r"[0-9a-f]{40}",args.parent) and re.fullmatch(r"[0-9a-f]{64}",args.packet_manifest_sha256)
    assert args.packet_manifest_sha256==PACKET_PIN
    packet=frozen(PACKET,PACKET_PIN)
    source=frozen(SOURCE,SOURCE_PIN)
    closing=json.loads((ROOT/CLOSING).read_bytes())
    assert closing["closing_review_passed"] is True and closing["packet_manifest_sha256"]==args.packet_manifest_sha256
    assert closing["source_manifest_sha256"]==SOURCE_PIN and closing["launch_builder"]["sha256"]==meta((ROOT/BUILDER).read_bytes())["sha256"]
    assert closing["result_builder"]["sha256"]==meta((ROOT/RESULT).read_bytes())["sha256"]==RESULT_PIN
    assert meta(packet["review/static_check.py"])["sha256"]==CHECKER_PIN
    spec=importlib.util.spec_from_file_location("closed_v12_preflight",ROOT/PACKET/"review/static_check.py")
    checker=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(checker)
    report=checker.check()
    assert report==json.loads(packet["STATIC_REVIEW.json"]) and (report["module_count"],report["required_reports"])==(18,191)
    request=json.loads(packet["helper-request.json"])
    assert request["previous_v11_failure"]["receipt_sha256"]==closing["v11_failure_receipt_sha256"]==PRIOR_RAW
    assert request["publication"]["remote_packet"]==PREFIX+"/"+PACKET and request["publication"]["workflow_path"]==WORKFLOW
    assert request["repaired_final_module_sha256"]==meta(source["PatternNormalization35Review.lean"])["sha256"]==FINAL_PIN
    assert source["PatternNormalization35Review.lean"]==packet["derived/PatternNormalization35Review.lean"]
    summary={"parent_expected":args.parent,"packet_manifest_sha256":args.packet_manifest_sha256,"source_manifest_sha256":SOURCE_PIN,
             "required_modules":18,"required_reports":191,"diagnostic_only":False,"diagnostic_reports_added_to_full_inventory":0,
             "workflow_replacement_only":WORKFLOW,"all_nonworkflow_paths_new":True}
    if args.check_only:
        print(json.dumps({**summary,"preflight_passed":True,"outputs_written":False},indent=2))
        return
    folder,transport = ROOT / "bridge-update-v12", ROOT / "bridge-update-transport-v12"
    assert not folder.exists() and not transport.exists(),"Refusing to replace prepared outputs"
    update = PREFIX + "/updates/bridges-v12"
    payload = {}
    def add(path,data):
        rel = PurePosixPath(path)
        assert not rel.is_absolute() and ".." not in rel.parts and path not in payload
        assert (path == WORKFLOW or path.startswith(PREFIX+"/")) and not path.endswith((".zip",".gz"))
        assert not re.search(r"Automation_[0-9a-f]{32}|BEGIN_FOREGROUND_[A-Za-z0-9]|ghp_[A-Za-z0-9]{20,}",data.decode())
        payload[path] = data
    for name,data in packet.items():
        add(PREFIX+"/"+PACKET+"/"+name,data)
    add(WORKFLOW,packet["replay.yml"])
    for name,data in source.items():
        add(update+"/source/"+name,data)
    for name in [BUILDER,RESULT,"prepare_bridge_update.py",CLOSING]:
        add(update+"/"+name,(ROOT/name).read_bytes())
    add(update+"/STATUS.json",encoded({**summary,"kind":"final_normalization_repair_full_conditional_bridge",
        "previous_v11_failure":request["previous_v11_failure"],"previous_accepted_modules":17,
        "previous_accepted_dependency_reports":183,"pending_final_module_reports":8,"repaired_final_module_sha256":FINAL_PIN,
        "new_hosted_result_observed":False,"helper_check_passed":False,"official_checked":False,"full_root_accepted":False,"publication_ready":False}))
    manifest_path = update+"/MANIFEST.json"
    add(manifest_path,encoded({"parent_expected":args.parent,"files":[{"path":n,**meta(d)} for n,d in sorted(payload.items())],
        "self_excluded":manifest_path,"workflow_replacement_only":WORKFLOW,"all_nonworkflow_paths_new":True}))
    with TemporaryDirectory(dir=ROOT,prefix="modular-v12-assembly-") as tmp:
        staged,chunks_dir = Path(tmp)/"launch",Path(tmp)/"transport"
        chunks_dir.mkdir()
        entries,expected = [],[]
        for path,data in sorted(payload.items()):
            f = staged/path
            f.parent.mkdir(parents=True,exist_ok=True)
            f.write_bytes(data)
            entries.append({"path":path,"mode":"100644","type":"blob","content":data.decode()})
            expected.append({"path":path,"mode":"100644","type":"blob",**meta(data)})
        contents = json.dumps(entries,ensure_ascii=False)
        chunks = []
        for i,start in enumerate(range(0,len(contents),500000)):
            name = f"tree-text-{i:03d}.jsonpart"
            (chunks_dir/name).write_text(contents[start:start+500000])
            chunks.append(name)
        summary.update(entries=len(entries),text_entries=len(entries),text_chunks=chunks,blobs=[],
                       bytes=sum(m["bytes"] for m in expected),manifest_sha256=meta(payload[manifest_path])["sha256"],
                       workflow_replacement_only=WORKFLOW,all_nonworkflow_paths_new=True)
        (chunks_dir/"index.json").write_bytes(encoded(summary))
        (chunks_dir/"readback-expected.json").write_bytes(encoded(expected))
        assert not folder.exists() and not transport.exists()
        staged.rename(folder)
        try:
            chunks_dir.rename(transport)
        except OSError:
            folder.rename(staged)
            raise
    print(json.dumps({k:v for k,v in summary.items() if k!="text_chunks"},indent=2))


if __name__ == "__main__":
    main()
