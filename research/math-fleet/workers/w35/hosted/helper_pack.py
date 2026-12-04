#!/usr/bin/env python3
"""Freeze six local helper files into the manifest for hosted validation."""
import argparse
import importlib.util
from pathlib import Path

path = Path(__file__).resolve().with_name("helper_verify.py")
spec = importlib.util.spec_from_file_location("w35_helper_verify", path)
helper = importlib.util.module_from_spec(spec)
spec.loader.exec_module(helper)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    records = []
    for q in helper.QS:
        source = args.sources / ("Chain" + str(q) + ".lean")
        raw = source.read_bytes()
        module, declarations = helper.inspect_helper(raw.decode("utf-8"), q)
        records.append({"q": q, "source": helper.HELPER_ROOT + source.name,
                        "sha256": helper.V.sha256(raw), "required_module": module,
                        "declarations": declarations, "balance_theorem": "OMA.W35.w35_k_q" + str(q)})
    packet = {"schema_version": 1, "scope": "helper_validation_only", "target_id": helper.TARGET,
              "official_checked": False, "target_complete": False,
              "checker_commit": helper.V.CHECKER, "formal_commit": helper.V.FORMAL,
              "helpers": records}
    helper.validate_packet(packet)
    helper.V.write_json(args.output, packet)
    print(str(args.output) + ": six helpers, " + str(sum(len(r["declarations"]) for r in records)) + " declared theorems")


if __name__ == "__main__":
    main()
