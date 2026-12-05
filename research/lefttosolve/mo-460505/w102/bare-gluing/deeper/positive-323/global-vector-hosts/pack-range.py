"""Store one completed incidence-sensitive RREF shard as a portable bitset."""
import argparse
import base64
import hashlib
import json
from pathlib import Path
import zlib

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prefix", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("start", type=int)
    parser.add_argument("end", type=int)
    args=parser.parse_args()
    stats=json.loads(args.prefix.with_suffix(".json").read_bytes())
    data=args.prefix.with_suffix(".bin").read_bytes()
    assert stats["begin"]==args.start and stats["end"]==args.end
    assert stats["visited"]==args.end-args.start and len(data)==597872
    assert sum(v.bit_count() for v in data)==stats["possible_cells"]
    assert stats["templates"]>=stats["supports"] and stats["supports"]<=stats["disjoint"]
    payload={"input_signed_mask_sha256":"233fef2dcfd2c63c433b2076ea4918046c60863fe714756c42f0507f85f89b51",
             "incidence_labels_sha256":"af04632b58ff3bc9ce6e3101ae1f445db1650ce525e68c55a691f0c1f53760dc",
             "engine_commit":"8b4617259dcd6057a8f8661248580bf458355e87",
             "meaning":"A set bit is witnessed in a signed nonnative vector-plane model in this shard. Global exclusions require every shard and the separate native support union.",
             "stats":stats,"raw_bytes":len(data),"bitmask_sha256":hashlib.sha256(data).hexdigest(),
             "bitmask_zlib_base64":base64.b64encode(zlib.compress(data,9)).decode("ascii")}
    args.output.write_text(json.dumps(payload,sort_keys=True,separators=(",",":"))+"\n")

if __name__=="__main__":
    main()
