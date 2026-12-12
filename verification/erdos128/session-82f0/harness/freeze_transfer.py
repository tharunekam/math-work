#!/usr/bin/env python3
"""Add the original four-row transfer to a new, independently typed 9/25 request."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import binding, write_json


def bytes_binding(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


TRANSFER_CONTRACT = """
/-- The original table has exactly these four alternate-heavy rows. -/
theorem exact_rows : \u2200 k : Fin 13,
    W9061604VegaDonors.rowDomain k = (3 : Fin 4) \u2194
      k = 2 \u2228 k = 3 \u2228 k = 5 \u2228 k = 6 := by
  exact E128Session82f0.alternateHeavyRows

/-- All original hypotheses and the additional pushforward bound are explicit. -/
theorem exact_transfer
    (k : Fin 13) (hk : W9061604VegaDonors.rowDomain k = (3 : Fin 4))
    (w : W160VegaRounding.V \u2192 \u211d)
    (hw : \u2200 i, 0 \u2264 w i) (hn : (\u2211 i, w i) = 1)
    (hind : \u2200 I : Finset W160VegaRounding.V,
      (\u2200 x \u2208 I, \u2200 y \u2208 I, \u00ac W160VegaRounding.adj x y) \u2192
      (\u2211 x \u2208 I, w x) < (2 / 5 : \u211d))
    (hheavy : (1 / 2 : \u211d) < \u2211 p : Fin 8, w (.inl p))
    (support : \u2200 i, 0 < w i \u2192 W9061604VegaDonors.active k i = true)
    (hbound : \u2200 a : W9061604VegaDonors.X \u2192 Bool,
      (\u2200 i j, a i = true \u2192 a j = true \u2192
        \u00ac W9061604VegaDonors.donorRel true i j) \u2192
      (\u2211 i, if a i then
        W160SupportLift.push (W9061604VegaDonors.image k) w i else 0)
        \u2264 (9 / 25 : \u211d)) :
    \u2203 (I : Finset W160VegaRounding.V) (j : W160VegaRounding.V),
      j \u2209 I \u2227 (\u2211 i \u2208 I, w i) \u2264 (1 / 2 : \u211d) \u2227
      (1 / 2 : \u211d) - (\u2211 i \u2208 I, w i) \u2264 w j \u2227
      25 * W160VegaRounding.energy (W160VegaRounding.choose w I j) \u2264 1 := by
  exact E128Session82f0.alternateHeavyRow k hk w hw hn hind hheavy support hbound
"""


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--repository", required=True)
    p.add_argument("--base-request", required=True)
    p.add_argument("--output", required=True)
    args = p.parse_args()
    repo = Path(args.repository).resolve()
    base = Path(args.base_request).resolve()
    output = Path(args.output).resolve()
    if output.exists() or output.with_suffix(".expected.lean").exists():
        raise ValueError("Refuse to overwrite a frozen request or contract")
    req = json.loads(base.read_bytes())
    if (req.get("kind"), req.get("alpha"), req.get("schema_version")) != (
            "E128_DONOR_SUPPORT", "9/25", 1):
        raise ValueError("The reviewed extension is for the exact 9/25 donor request")
    if not re.fullmatch("[0-9a-f]{40}", req["source_commit"]):
        raise ValueError("Immutable source commit required")
    if req["modules"][-1]["module"] != "E128Session82f0.D1Bind":
        raise ValueError("The original donor bind must remain last before its transfer")
    old = req["contract"]["content"]
    if any(req["contract"][k] != v for k, v in bytes_binding(old.encode()).items()):
        raise ValueError("Original independent contract binding mismatch")
    ending = "\nend E128Expected82f0\n"
    if req["contract"]["module"] != "E128Expected82f0" or old.count(ending) != 1:
        raise ValueError("Unexpected original independent contract namespace")
    source_path = "lemmas/E128Session82f0/D1Transfer.lean"
    data = subprocess.check_output(["git", "show", req["source_commit"] + ":" + source_path], cwd=repo)
    req["modules"].append({"module": "E128Session82f0.D1Transfer", "path": source_path,
                           **bytes_binding(data)})
    contract = old.replace("import E128Session82f0.D1Bind\n",
                           "import E128Session82f0.D1Transfer\n", 1)
    contract = contract.replace(ending, "\n" + TRANSFER_CONTRACT + ending)
    req["contract"] = {"module": "E128Expected82f0", "content": contract,
                       **bytes_binding(contract.encode())}
    req["theorems"] += ["E128Session82f0.alternateHeavyRows", "E128Session82f0.alternateHeavyRow",
                        "E128Expected82f0.exact_rows", "E128Expected82f0.exact_transfer"]
    req["scope"] += "; original rows2,3,5,6 transfer retaining the literal9/25 pushforward bound"
    req["request_extension"] = {
        "base_request_path": base.relative_to(repo).as_posix(), "base_request": binding(base),
        "added_source": source_path, "driver_and_strict_gates_changed": False,
        "new_contracts": ["E128Expected82f0.exact_rows", "E128Expected82f0.exact_transfer"],
    }
    output.parent.mkdir(parents=True, exist_ok=True)
    write_json(output, req)
    output.with_suffix(".expected.lean").write_bytes(contract.encode())
    print(json.dumps({"request": str(output), "binding": binding(output),
                      "source_commit": req["source_commit"], "modules": len(req["modules"]),
                      "contract": bytes_binding(contract.encode()),
                      "named_theorems_before_final_exact_type": len(req["theorems"])}, indent=2))


if __name__ == "__main__":
    main()
