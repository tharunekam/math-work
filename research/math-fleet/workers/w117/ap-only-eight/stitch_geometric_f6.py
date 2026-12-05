"""Rebuild and hash both complete F6 witnesses from the original leaves and checked cuts."""
from hashlib import sha256
from pathlib import Path
import argparse
import gzip
import json
import struct

def digest(data):
    return sha256(data).hexdigest()

def read_json(path):
    return json.loads(path.read_bytes())

def stitch(source, results, variant):
    count = 0
    def collect(label):
        nonlocal count
        if len(label) == 6:
            receipt = read_json(results/variant/(label+".json"))
            raw = gzip.decompress((source/(label+".ptree.gz")).read_bytes())
            assert digest(raw) == receipt["source_raw_sha256"]
            at = 0
            pieces = []
            for a,b in sorted(receipt["delta_ranges"]):
                assert at <= a < b-1 and 2*b <= len(raw) and raw[2*b-2:2*b] != bytes(2)
                pieces.extend((raw[2*at:2*a], bytes(2)))
                at = b
            pieces.append(raw[2*at:])
            modified = b"".join(pieces)
            assert digest(modified) == receipt["output_raw_sha256"]
            assert len(modified) == 2*receipt["retained_operations"]
            count += 1
            return raw, modified, receipt["signed_guard"]
        node = read_json(source/(label+"-joined.json"))
        split = node["split_dimacs"]
        first, first_new, yes = collect(label+"T")
        second, second_new, no = collect(label+"F")
        assert sorted(yes) == sorted([split,*node["guard"]])
        assert sorted(no) == sorted([-split,*node["guard"]])
        tail = struct.pack("<H",split)
        return first+second+tail, first_new+second_new+tail, node["guard"]
    raw, result, guard = collect("r")
    assert count == 32 and digest(raw) == "90638bc0fbf45311821926d3380cbcb5050a7cfa8780323ab4fbc5da3cf12515"
    meta = read_json(results/"summary.json")[variant]
    assert len(raw) == 2*meta["original_operations"] and len(result) == 2*meta["retained_operations"]
    return {"signed_guard":guard,"original_sha256":digest(raw),"projected_sha256":digest(result),
            "original_conflicts":(len(raw)//2+1)//2,"projected_conflicts":(len(result)//2+1)//2,
            "projected_operations":len(result)//2,"saved_original_conflicts":(len(raw)-len(result))//4,
            "input_rows_sha256":meta["cut_list_sha256"],"replaced_source_subtrees":meta["changes"]}

def main():
    app = argparse.ArgumentParser(description=__doc__)
    app.add_argument("original_directory",type=Path)
    app.add_argument("projection_directory",type=Path)
    args = app.parse_args()
    results = {variant:stitch(args.original_directory,args.projection_directory,variant)
               for variant in ["geometry44","combined462"]}
    results["prior_418"] = {"commit":"ed53f4b93556418776c3d06d274a508cf06006e3",
                            "projected_sha256":"09e7d9cddaea107084d7f601003d7dc6974f174fb8ed62d6444f45db7c9888cc",
                            "projected_conflicts":4183902}
    results["additional_conflicts_removed_from_prior_418"] = 4183902-results["combined462"]["projected_conflicts"]
    (args.projection_directory/"complete-witnesses.json").write_text(json.dumps(results,indent=2)+"\n")
    print(json.dumps(results,indent=2))
if __name__ == "__main__":
    main()
