"""Prove a partial shard can be finished without rechecking its validated PR/head pairs."""
from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import shutil
import sys
import tempfile
from types import SimpleNamespace
from unittest.mock import patch

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import check_dynamic_paths as fixture
import recover_shard as restore

c=fixture.c
with tempfile.TemporaryDirectory() as temp, redirect_stdout(io.StringIO()):
    base_dir=Path(temp);repo=base_dir/"git";repo.mkdir()
    fixture.git(repo,"init","-q");fixture.git(repo,"config","user.name","fixture");fixture.git(repo,"config","user.email","fixture@example.invalid")
    fixture.git(repo,"config","uploadpack.allowFilter","true");fixture.git(repo,"config","uploadpack.allowAnySHA1InWant","true")
    fixture.write(repo,"readme","before");a=fixture.commit(repo,"canonical")
    fixture.write(repo,fixture.R42,"explicit filing");b=fixture.commit(repo,"[batch]")
    fixture.write(repo,fixture.STMT,"input");z=fixture.commit(repo,"statement")
    pins=[(110,a),(120,b),(130,a),(130,b),(140,b),(150,z),(161,z)]
    manifest={(n,h):{"number":n,"sha":h,"base":None} for n,h in pins}
    checksum=c.digest("".join(f"{n}\t{h}\n" for n,h in sorted(pins)).encode())
    scope=fixture.new_scope(base_dir,a);mod=c.load_helper(fixture.HELPER);mod.REMOTE=repo.as_uri()
    receipts=base_dir/"receipts"
    args=SimpleNamespace(scope=scope,helper=fixture.HELPER,shards=10,index=0,sha256=checksum,
        request_meta=fixture.REQ,chunk=384,minutes=2,out=receipts,prior=None,prior_sha256=None)
    with patch.object(c,"load_helper",return_value=mod):
        for i in range(10):
            args.index=i;assert c.worker(args,manifest)==0
        original=receipts/"shard-0.jsonl"
        old=original.read_text().splitlines();head=old[0]
        actual={(j["number"],j["sha"]):j for j in map(json.loads,old[1:])}
        # A true file addition from the fixture's base/head, represented by the production fallback.
        api=mod.Auditor(base_dir/"api",30,10)
        def metadata(path,*unused):
            if "/files?" in path:return [{"filename":fixture.R42,"status":"added","sha":fixture.git(repo,"rev-parse",b+":"+fixture.R42)}]
            return {"number":120,"head":{"sha":b},"base":{"sha":a},"changed_files":1}
        api.api=metadata
        diff=c.file_fallback(api,manifest[(120,b)],scope);api.db.close()
        diff_record=c.pack_record(checksum,manifest[(120,b)],diff,scope)
        lost=c.pack_record(checksum,manifest[(130,a)],{"method":"unresolved","reason":"timeout"},scope)
        wrong={**actual[140,b],"sha256":"0"*64}
        source=base_dir/"interrupted.jsonl"
        lines=[head,c.canonical(actual[110,a]),c.canonical(diff_record),c.canonical(lost),c.canonical(wrong),c.canonical(actual[150,z]),c.canonical(actual[150,z])]
        source.write_text("\n".join(lines)+'\n{"number":130,"sha":')
        args.index=0;args.prior=source;args.prior_sha256=c.file_digest(source);args.out=base_dir/"recovered"
        with patch.object(c,"worker",wraps=c.worker) as probe:
            report=restore.recover(c,args,manifest)
            assert probe.call_count==1
            assert set(probe.call_args.args[1])=={(130,a),(130,b),(140,b),(150,z)}
        assert report["filing_rows_complete"] and report["reused_verified_pairs"]==2 and report["new_verified_pairs"]==4
        assert report["source_rows_discarded"]=={"duplicated_pair":1,"invalid_evidence_or_digest":1,"truncated_final_row":1}
        result=args.out/"shard-0.jsonl"
        records={(x["number"],x["sha"]):x for x in map(json.loads,result.read_text().splitlines()[1:])}
        assert records[110,a]==actual[110,a] and records[120,b]==diff_record
        # Feed one rebuilt partition and the nine untouched receipts into the ordinary aggregate.
        shutil.copyfile(result,original);args.receipts=receipts;args.out=base_dir/"result"
        assert c.aggregate(args,manifest)==0
        merged=json.loads((args.out/"summary.json").read_text())
        assert merged["manifest_pairs"]==7 and merged["filing_coverage_complete"] and not merged["full_tree_coverage_complete"]
        assert any(r["number"]==120 and r["method"]=="complete_diff" for r in merged["matches"][scope.key(fixture.A)])
        args.out=base_dir/"zero";args.prior=result;args.prior_sha256=c.file_digest(result)
        with patch.object(c,"worker",side_effect=AssertionError("No recheck allowed")):
            assert restore.recover(c,args,manifest)["submitted_to_checker"]==0
        args.out=base_dir/"fresh";args.prior=None;args.prior_sha256=None
        assert restore.recover(c,args,manifest)["submitted_to_checker"]==6
        altered=base_dir/"wrong-shard.jsonl";altered.write_text(c.canonical({**json.loads(head),"shard":9})+"\n")
        args.out=base_dir/"wrong";args.prior=altered;args.prior_sha256=c.file_digest(altered)
        try:restore.recover(c,args,manifest)
        except ValueError:pass
        else:raise AssertionError("Wrong-header artifact accepted")
print(json.dumps({"original_pairs":7,"restored_partition_pairs":6,"verified_rows_reused":2,"rescanned_exact_or_unresolved_pairs":4,
                  "validated_stable_diff_reused":True,"original_aggregate_passed":True,"multiple_versions_preserved":True,
                  "missing_artifact_reruns_just_its_partition":True,"truncated_bad_hash_and_duplicates_handled":True,
                  "unchanged_complete_source_zero_checks":True,"wrong_source_header_rejected":True}))
