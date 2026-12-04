"""Extract a small genuine v9 subtree whose recorded rank codes pass Strong."""
import hashlib
import io
import json
from pathlib import Path
import tarfile

from durable_sharp_v9_residue import Model
from quantized_cutoff_exact import round_cutoff
from rank_cutoff_experiment import Bits, decode_codes

BASE = Path(__file__).resolve().parent


def sha(x):
    return hashlib.sha256(x).hexdigest()


def main():
    binpath = BASE / "v9_rank_0_100000.bin"
    src = BASE / "v9_rank_0_100000.json"
    report = json.loads(src.read_text())
    data = binpath.read_bytes()
    assert sha(data) == report["payload_sha256"]
    archive = BASE / "v9_high_100000.tar.gz"
    assert sha(archive.read_bytes()) == report["archive_sha256"]
    rows = {}
    with tarfile.open(archive, "r:gz") as tf:
        for m in tf:
            if m.name.endswith("/checkpoint.json"):
                cp = json.load(tf.extractfile(m))
            if "/chunks/sealed" in m.name:
                for line in tf.extractfile(m):
                    r = json.loads(line)
                    rows[r["id"]] = r
    pending = {f["id"]:f for f in cp["frames"]}
    codes = {rid:(k, e) for rid, (k,e,_) in zip(sorted(rows),decode_codes(data,len(rows)),strict=True)}
    arith = (BASE/"SevenArith.snapshot.lean").read_text()
    strong = Model("high", arith, 2**21, 7, 16, 8, True, True,
                   mersenne_odd_tail=True, reserved_none=True)
    v9 = Model("high", arith, 2**21, 7, 16, 8, True, True, mersenne_odd_tail=True,
               mersenne_window=True, reserved_none=True, residue_modulus=1155)

    def state(r):
        out = []
        while r["parent"] is not None:
            out.append(r["incoming_prime"])
            pid = r["parent"]
            r = rows[pid] if pid in rows else pending[pid]
        return out+[23,137,547]

    def recode(model,r,X,k,e):
        params = model.params(X)
        N = r["N"]
        S, Z, O, _ = params
        known = {p for p in X if N <= p}
        if k is None:
            cutoff = N+(e[0]<<e[1])
            rough_h = None
        elif k == 0 and N >= 5 and model.sharp(X,params,N,16*N):
            cutoff = N
            rough_h = None
        else:
            rough_h = max(5,N)
            while not model.rough(params,rough_h):
                rough_h *= 2
            H = round_cutoff(N,rough_h,8)
            broad = [p for p in model.range_candidates(X,O,S,N,H)
                     if not model.skip(p,known,S,Z)]
            assert k <= len(broad)
            cutoff = broad[k] if k < len(broad) else H
        children = [p for p in model.range_candidates(X,O,S,N,cutoff)
                    if not model.skip(p,known,S,Z)]
        return cutoff, model.sharp(X,params,cutoff,16*cutoff), children, rough_h

    candidates = [r for r in rows.values() if 8 <= r["subtree_nodes"] <= 24
                  and len(r["children"]) >= 2]
    candidates.sort(key=lambda r:(r["N"].bit_length(), abs(r["subtree_nodes"]-15),r["id"]))
    for top in candidates:
        sub, bits = [], Bits()
        for i in range(top["id"],top["id"]+top["subtree_nodes"]):
            r = rows[i]
            X = state(r)
            if not strong.sharp(X,strong.params(X),r["U"],r["V"]):
                break
            k,e = codes[i]
            u,ok,children,h = recode(strong,r,X,k,e)
            u0,ok0,children0,_ = recode(v9,r,X,k,e)
            expected = [p for p,_ in r["children"]]
            if not (ok and ok0 and u == u0 and children == children0 == expected):
                break
            bits.emit(k if k is not None else len(expected),e)
            sub.append({"id":i,"N":r["N"],"old_U":r["U"],"old_V":r["V"],
                        "rank":k,"explicit":e,"unrounded_rough_ceiling":h,
                        "decoded_U":u,"decoded_V":16*u,"children":r["children"]})
        else:
            source = BASE.parent/"optimized/SevenHighStrong.lean"
            out = {
                "scope":"Source-bound complete real v9 subtree; guards re-evaluated in Python against exact Strong formulas; no kernel assertion",
                "generator_sources":{p:sha((BASE/p).read_bytes()) for p in
                    ("extract_rank_strong_fixture.py","rank_cutoff_experiment.py","quantized_cutoff_exact.py",
                     "durable_sharp_v9_residue.py","sharp_model_base.py","SevenArith.snapshot.lean")},
                "strong_lean_source_sha256":sha(source.read_bytes()),
                "original_v9_100k_archive_sha256":sha(archive.read_bytes()),
                "original_rank_payload_sha256":sha(data), "configuration":cp["config"],
                "strong_python_model":"global modulus 0, no finite Mersenne window, C4 tail, mod3 H, High no-slot, Fermat 2/3/5",
                "all_archived_guards_pass_strong":True,"all_rank_guards_pass_strong":True,
                "all_child_lists_exact":True,"identical_decoded_U_under_v9_and_strong":True,
                "top":top,"X":state(top),"N":top["N"],"records":sub,
                "payload_bits":bits.n,"payload_hex_lsb_first":bits.data.hex(),
                "sentinel_nat_decimal":str((1<<bits.n)+int.from_bytes(bits.data,"little")),
                "threshold":5,"window_multiplier":16,"grid_bits":8,
            }
            p=BASE/"rank-packing-pilot-v9-strong.json"
            assert not p.exists()
            p.write_text(json.dumps(out,indent=2)+"\n")
            print(json.dumps({"id":top["id"],"X":out["X"],"N":out["N"],
                              "nodes":len(sub),"bits":bits.n,"sha256":sha(p.read_bytes())}))
            return
    raise RuntimeError("No matching subtree found")


if __name__ == "__main__":
    main()
