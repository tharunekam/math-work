#!/usr/bin/env python3
"""Preflight and stage a text-only full 18/191 launch after genuine V2 pair success and closing."""
import argparse
import importlib.util
import json
from pathlib import Path, PurePosixPath
import re
import sys
from tempfile import TemporaryDirectory
from prepare_bridge_update import ROOT, PREFIX, encoded, frozen, meta

sys.dont_write_bytecode=True
PACKET="hosted-lean-bridges-v11"
SOURCE="c3333-pattern-adjacent-pair-fallback-v2"
SOURCE_PIN="f90a64ab678d01dcdf386bc22b009de895af463a956b220273f0d56e3ce9d2dc"
FULL_PIN="8f147b0d4d837f4aff8799b794325ee59729f0a0352822edb9c6860d00dc506d"
MODULAR_PIN="e42ae5471aa8913e1043741999cc1dc8366d488d3c26b3bff3a81d4f25de6778"
WORKFLOW=".github/workflows/c3333-independent-bridges.yml"
BUILDER="prepare_bridge_launch_v11.py"
STAGE="prepare_repaired_modular_v11_stage.py"
SEAL="seal_repaired_modular_v11.py"
RESULT="prepare_repaired_modular_v11_completed_results.py"
CLOSING="V11-CLOSING-REVIEW.json"
SEAL_PIN="b4407d92d28008006baf9202d360d6a289d56fb747da183a7676781471d55e22"
STAGE_PIN="39b07cd9ae603d2c358fb9578f44c09281402ca49270315afb285b62ee3dc6c6"
RESULT_PIN="55fffa346324f333b51d0bb9e14145b9cc36bd12cdf7e40b0ba4237c013c4996"


def main():
    if not __debug__:raise SystemExit("Launch preflight requires Python assertions enabled")
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--parent",required=True)
    cli.add_argument("--packet-manifest-sha256",required=True)
    cli.add_argument("--check-only",action="store_true")
    args=cli.parse_args()
    assert re.fullmatch(r"[0-9a-f]{40}",args.parent) and re.fullmatch(r"[0-9a-f]{64}",args.packet_manifest_sha256)
    packet=frozen(PACKET,args.packet_manifest_sha256)
    source=frozen(SOURCE,SOURCE_PIN)
    closing=json.loads((ROOT/CLOSING).read_bytes())
    assert closing["closing_review_passed"] is True and closing["packet_manifest_sha256"]==args.packet_manifest_sha256
    assert closing["source_manifest_sha256"]==SOURCE_PIN and closing["launch_builder"]["sha256"]==meta((ROOT/BUILDER).read_bytes())["sha256"]
    assert closing["result_builder"]["sha256"]==meta((ROOT/RESULT).read_bytes())["sha256"]==RESULT_PIN
    assert meta((ROOT/STAGE).read_bytes())["sha256"]==STAGE_PIN
    assert meta((ROOT/SEAL).read_bytes())["sha256"]==meta(packet["review/static_check.py"])["sha256"]==SEAL_PIN
    spec=importlib.util.spec_from_file_location("closed_v11_preflight",ROOT/PACKET/"review/static_check.py")
    checker=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(checker)
    report=checker.check()
    assert report==json.loads(packet["STATIC_REVIEW.json"]) and (report["module_count"],report["required_reports"])==(18,191)
    request=json.loads(packet["helper-request.json"])
    assert request["successful_adjacent_pair_diagnostic"]["receipt_sha256"]==closing["successful_pair_receipt_sha256"]
    assert request["publication"]["remote_packet"]==PREFIX+"/"+PACKET and request["publication"]["workflow_path"]==WORKFLOW
    assert request["repaired_full_candidate_sha256"]==meta(source["PatternNormalization35Review.lean"])["sha256"]==FULL_PIN
    assert request["repaired_transpose_module_sha256"]==MODULAR_PIN
    summary={"parent_expected":args.parent,"packet_manifest_sha256":args.packet_manifest_sha256,"source_manifest_sha256":SOURCE_PIN,
             "required_modules":18,"required_reports":191,"diagnostic_only":False,"diagnostic_reports_added_to_full_inventory":0,
             "workflow_replacement_only":WORKFLOW,"all_nonworkflow_paths_new":True}
    if args.check_only:
        print(json.dumps({**summary,"preflight_passed":True,"outputs_written":False},indent=2))
        return
    folder,transport = ROOT / "bridge-update-v11", ROOT / "bridge-update-transport-v11"
    assert not folder.exists() and not transport.exists(),"Refusing to replace prepared outputs"
    update = PREFIX + "/updates/bridges-v11"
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
    split = ROOT/"c3333-pattern-modular-v1"
    add(update+"/original-split/inventory.json",(split/"inventory.json").read_bytes())
    for row in json.loads((split/"inventory.json").read_bytes())["modules"]:
        name="derived/"+row["module"]+".lean"
        data=(split/name).read_bytes()
        assert meta(data)["sha256"]==row["sha256"]
        add(update+"/original-split/"+name,data)
    for name in [BUILDER,RESULT,STAGE,SEAL,"prepare_modular_bridge_stage.py","prepare_bridge_update.py",CLOSING]:
        add(update+"/"+name,(ROOT/name).read_bytes())
    add(update+"/STATUS.json",encoded({**summary,"kind":"full_repaired_modular_conditional_bridge",
        "successful_adjacent_pair_diagnostic":request["successful_adjacent_pair_diagnostic"],
        "previous_post12_sibling_evidence":request["previous_post12_sibling_evidence"],
        "previous_pair_v1_failure":request["previous_pair_v1_failure"],"previous_full_run":47299524934,
        "previous_full_false_receipt_sha256":request["previous_false_receipt_sha256"],"source_candidate_sha256":FULL_PIN,
        "previous_accepted_modules":11,"previous_accepted_dependency_reports":165,"pending_original_namespace_reports":26,
        "new_hosted_result_observed":False,"helper_check_passed":False,"official_checked":False,"full_root_accepted":False,"publication_ready":False}))
    manifest_path = update+"/MANIFEST.json"
    add(manifest_path,encoded({"parent_expected":args.parent,"files":[{"path":n,**meta(d)} for n,d in sorted(payload.items())],
        "self_excluded":manifest_path,"workflow_replacement_only":WORKFLOW,"all_nonworkflow_paths_new":True}))
    with TemporaryDirectory(dir=ROOT,prefix="modular-v11-assembly-") as tmp:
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
