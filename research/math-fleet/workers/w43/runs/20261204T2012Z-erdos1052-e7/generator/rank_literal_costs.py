"""Count the exact ASCII bytes of decimal-Nat declarations for a rank stream.

This emits a cost receipt, not a Lean source, checker build or root theorem.
"""
import hashlib
import json
from pathlib import Path
import sys
from rank_cutoff_experiment import decode_codes

BASE = Path(__file__).resolve().parent
sys.set_int_max_str_digits(200000)


def sha(x):
    return hashlib.sha256(x).hexdigest()


def main():
    base = BASE / "v9_rank_0_100000"
    report = json.loads(base.with_suffix(".json").read_text())
    buf = base.with_suffix(".bin").read_bytes()
    assert sha(buf) == report["payload_sha256"]
    m = int.from_bytes(buf, "little")
    ends = [0] + [at for _, _, at in decode_codes(buf, report["closed_rows"])]
    assert ends[-1] == report["payload_bits"] and m.bit_length() <= ends[-1]
    output = {"scope": "Exact measured cost of generated decimal-literal declaration text only; excludes all semantic Lean code",
              "source_sha256": sha(Path(__file__).read_bytes()), "payload_sha256": sha(buf),
              "data_record_count": report["closed_rows"], "payload_bits": ends[-1],
              "layout": "One high sentinel bit per block; LSB-first payload. ASCII line: private def rankBlockNNNNN : Nat := <decimal> followed by newline.",
              "variants": []}
    for block_size in (report["closed_rows"], 8192, 4096, 1024, 256, 64):
        digest = hashlib.sha256()
        size, digits, blocks = 0, 0, 0
        for i in range(0, len(ends)-1, block_size):
            a, b = ends[i], ends[min(i+block_size, len(ends)-1)]
            w = b - a
            n = (1 << w) + ((m >> a) & ((1 << w)-1))
            literal = str(n)
            line = ("private def rankBlock%05d : Nat := %s\n" % (blocks, literal)).encode("ascii")
            assert int(literal).bit_length() == w+1
            size += len(line)
            digits += len(literal)
            digest.update(line)
            blocks += 1
        output["variants"].append({"records_per_block": block_size, "block_count": blocks,
                                   "decimal_digits": digits, "actual_declaration_bytes": size,
                                   "actual_declaration_text_sha256": digest.hexdigest()})
    p = BASE / "v9_rank_literal_costs.json"
    assert not p.exists()
    p.write_text(json.dumps(output, indent=2)+"\n")
    print(json.dumps(output["variants"], indent=2))


if __name__ == "__main__":
    main()
