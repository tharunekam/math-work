"""Independently bind main sources, appended guards, receipts and actual diagnostic messages."""
import hashlib
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
facts={
 "window-sound-v2":{
  "file":"BitWindowSound.lean","pin":"62a51bec663da8430345951121aeb731e7a7e8a9dc090ef21b36e75bbe5da56f",
  "guard_types":["window15_correct","expand15_correct"],
  "axioms":{"window15_correct":["propext","Quot.sound"],"expand15_correct":["propext","Quot.sound"],"almost_forces":["propext"]},
  "semantic_review":["The staged native and Lean joins realize allA && shifted(allB), and (almostA && shifted(allB)) || (allA && shifted(almostB)). The proof uses the same 1,2,4,8,12,14 offsets to cover 15 positions.",
                     "AlmostAt permits any one excepted position, including a window in which all 15 bits are already true. Given sound blue bits, a known-false bit at t and some actual red, almost_forces identifies t with the only position able to be red.",
                     "expand15 uses shifts 1,2,4,7; its soundness gives an originating anchor at offset 0..14 for every output set bit. One-way implications suffice for propagating sound forced facts."]},
 "lane-geometry-v1":{
  "file":"LaneGeometry.lean","pin":"ae62af59ac38ae7424496516cbb14bb325519436ab8121755e07e8046e391bca",
  "guard_types":["lowMask_lane","shiftLeft_lane","shiftRight_lane"],
  "axioms":{"lowMask_lane":["propext","Classical.choice","Quot.sound"],"shiftLeft_lane":["propext","Classical.choice","Quot.sound"],"shiftRight_lane":["propext","Quot.sound"]},
  "semantic_review":["For lane < width, point*width+lane < bound*width is equivalent to point < bound. lowMask_lane applies this to the finite anchor mask.",
                     "A right shift by distance*width advances the point exactly and preserves its lane. A left shift zeros the bit for distance>point, otherwise reads the same lane at point-distance.",
                     "progression_lane_index transports an offset inside the packed window to the same lane at start + offset*distance. All bounds involving an actual lane explicitly assume lane<width, which also excludes zero width."]}}
out={}
for group,f in facts.items():
    directory=ROOT/group
    source=ROOT/f["file"];guard=directory/"WindowAudit.lean";receipt=directory/"run.json";r=json.loads(receipt.read_text())
    assert sha(source)==r["source_sha256"]==f["pin"] and guard.read_bytes().startswith(source.read_bytes())
    assert sha(guard)==r["guarded_source_sha256"] and r["exit_code"]==0 and r["status"]=="finished" and r["source_unchanged"] and r["guarded_source_unchanged"]
    assert not r["official_checker_run"] and not r["full_H2_checked"]
    for file,val in r["outputs"].items():assert sha(directory/file)==val["sha256"] and (directory/file).stat().st_size==val["bytes"]
    msgs=[json.loads(x) for x in (directory/"stdout.jsonl").read_text().splitlines()]
    assert not any(m["severity"]=="error" for m in msgs)
    text=[m["data"] for m in msgs if m["severity"]=="information"]
    assert all(any(t.startswith("Green14Packed."+name+" ") for t in text) for name in f["guard_types"])
    for name,axs in f["axioms"].items():
        assert ("'Green14Packed."+name+"' depends on axioms: ["+", ".join(axs)+"]") in text
    out[group]={**f,"guarded_source_sha256":sha(guard),"receipt_sha256":sha(receipt),"stdout_sha256":sha(directory/"stdout.jsonl"),
                "root_source_exact_prefix_of_compiled_guard":True,"receipt_files_hash_and_sizes_match":True,"terminal_exit_code":0,
                "warnings":[[m.get("kind"),m["data"].splitlines()[0]] for m in msgs if m["severity"]=="warning"],"errors":0}
out["scope"]="Generic arithmetic and propagation-window results only. They do not establish the red-triple rule, all 15-row board coverage, compatible queue repacking, exhaustive learned branch hints, closure on any residual, or H2."
(HERE/"foundation-audit.json").write_text(json.dumps(out,indent=2)+"\n")
print("Bound",len(facts),"terminal Lean receipts to both source and raw messages")
