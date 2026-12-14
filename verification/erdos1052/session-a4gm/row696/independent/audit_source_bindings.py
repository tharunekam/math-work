#!/usr/bin/env python3
"""Bind one original row to immutable sources and the current registered goal.

This is a byte/source/table audit, not a Lean proof of row acceptance. It does
not run Lean, trust numerical witness generation, or claim registered H3.
"""

import datetime as dt
import hashlib
import json
from pathlib import Path
import re
import subprocess


HERE = Path(__file__).resolve().parent
REPO = HERE.parents[4]
RUNTIME = REPO.parent / "tools-runtime/h3"
SOURCE_COMMIT = "61fa3e91347285df3e135ed9ecc204f34b9a0f56"


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def git_sha(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def read_git(path):
    return subprocess.check_output(["git", "show", SOURCE_COMMIT + ":" + path], cwd=REPO)


def require(value, message):
    if not value:
        raise RuntimeError(message)


def nat_list(text):
    tokens = text.strip().split(",")
    require(all(re.fullmatch(r"\s*(?:0x[0-9a-fA-F]+|[0-9]+)\s*", token)
                for token in tokens), "Nonliteral entry in reviewed original table")
    return [int(token.strip(), 0 if token.strip().startswith("0x") else 10) for token in tokens]


def definition(text, name):
    pattern = re.compile(r"^def " + re.escape(name) + r"\b.*?(?=\n(?:def|theorem|private |namespace |end)|\Z)", re.M | re.S)
    matches = pattern.findall(text)
    require(len(matches) == 1, "Ambiguous or missing definition: " + name)
    return matches[0].strip()


def main():
    receipt = {
        "session_id": "sess-20261214-0603-a4gm",
        "claim_commit": "d1df1c88b5df39b1ef771448a775e10c177f76c4",
        "scope": "h3_row696_ordinary18593_packed_a4gm source bindings only",
        "source_commit": SOURCE_COMMIT,
        "started_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "status": "in_progress", "row_acceptance_proved": False,
        "registered_H3_proved": False, "official_stock_checked": False,
        "new_Lean_commands_run": 0, "audit_driver_sha256": sha256(Path(__file__).read_bytes()),
    }
    try:
        paths = {
            "original_row": "lemmas/E1052H3Ced9/remaining/CellOrdinary18593.lean",
            "remaining_numeric": "lemmas/E1052H3Ced9/remaining/PureNumericDefault.lean",
            "packet_numeric": "lemmas/E1052H3Ced9/packet/PureNumericDefault.lean",
            "manifest": "lemmas/E1052H3Ced9/remaining/manifest.json",
        }
        raw = {key: read_git(path) for key, path in paths.items()}
        receipt["immutable_sources"] = {key: {"path": paths[key], "bytes": len(data),
            "sha256": sha256(data), "git_blob_sha1": git_sha(data)} for key, data in raw.items()}
        require(sha256(raw["original_row"]) == "40b63a7470fd85bb7ff0d77aff11ff8e28c92a5ad5ff60d747f31dd81e5253cf" and
                git_sha(raw["original_row"]) == "12884183dd7b8b311142077923f572d56d5473c8", "Wrong immutable original row")
        require(raw["packet_numeric"] == raw["remaining_numeric"] == (RUNTIME / "PureNumericDefault.lean").read_bytes(),
                "Original packet, remaining source and runtime are not byte-identical")
        require(sha256(raw["remaining_numeric"]) == "a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c" and
                git_sha(raw["remaining_numeric"]) == "900aa63f3c5c4f730f6bd0cf57e7bcab624fd965", "Wrong original numeric source")
        preflight = HERE.parent / "preflight"
        require(raw["original_row"] == (preflight / "CellOrdinary18593.original.lean").read_bytes() and
                raw["manifest"] == (preflight / "source-manifest.json").read_bytes(), "Preflight source bytes changed")
        manifest = json.loads(raw["manifest"])
        row = manifest["rows"][696]
        module = next(item for item in manifest["modules"] if item["module"] == "CellOrdinary18593")
        require(row["mode"] == "ordinary" and row["base"] == 18593 and row["original_index"] == 594 and
                module["sha256"] == sha256(raw["original_row"]), "Wrong original row/module mapping")
        original = raw["original_row"].decode()
        literal_matches = re.findall(r"0x[0-9a-f]+", original)
        require(literal_matches == [row["certificate"], row["certificate"]], "Original acceptance and position use different literals")
        require("theorem closed : (searchMode 18593 53 .ordinary).unresolved = 0 :=" in original and
                "single _ _ _ accepted" in original, "Original semantic conclusion changed")

        numeric = raw["remaining_numeric"].decode()
        ordinary_match = re.search(r"^def ordinaryRows : List Nat := \[([^\]]*)\]", numeric, re.M)
        require(ordinary_match is not None, "Missing ordinary row list")
        ordinary = nat_list(ordinary_match.group(1))
        chunks = re.findall(r"^def ordinary([0-9]+) : List Nat := \[([^\]]*)\]", numeric, re.M)
        require([int(index) for index, _ in chunks] == list(range(22)), "Changed certificate table chunk order")
        cells = [value for _, chunk in chunks for value in nat_list(chunk)]
        require(definition(numeric, "ordinaryCells") == "def ordinaryCells := " +
                " ++ ".join("ordinary" + str(index) for index in range(22)), "Changed certificate concatenation")
        require(len(ordinary) == len(cells) == 849 and ordinary[594] == 18593 and
                cells[594] == int(row["certificate"], 16), "Literal original table position mismatch")
        cell = cells[594]
        receipt["row"] = dict(row, packet_index=696, ordinary_table_length=len(ordinary),
            cell_bit_length=cell.bit_length(), packed_word_bit_length=(cell >> 7).bit_length(),
            cutoff_exponent=cell % 128, cutoff=str(2 ** (cell % 128)))
        receipt["numeric_runtime_object"] = {
            "path": str(RUNTIME / "PureNumericDefault.olean"),
            "sha256": sha256((RUNTIME / "PureNumericDefault.olean").read_bytes()),
        }
        require(receipt["numeric_runtime_object"]["sha256"] ==
                "17d6165e17493bfb30a5eff642ed152c886213d6f3b9c8b9f805c6779833f9b9", "Changed original native object")

        canonical_binding = json.loads((HERE / "canonical-binding.json").read_text())
        canonical = (HERE / "CanonicalParent.lean").read_bytes()
        require(git_sha(canonical) == canonical_binding["git_blob_sha1"], "Canonical source does not match live fetched blob")
        canonical_text = canonical.decode()
        canonical_h3 = definition(canonical_text, "H3")
        # Stop before the next declaration's documentation, which is not H3.
        canonical_h3 = canonical_h3.split("\n\n/--", 1)[0].strip()
        registered_mask = int(re.search(r"^def registeredMask : Nat := ([0-9]+)", numeric, re.M).group(1))
        canonical_mask = int(re.search(r"Nat.testBit ([0-9]+)", canonical_h3).group(1))
        require(registered_mask == canonical_mask, "Registered mask differs from original numeric source")
        require("((List.range w).countP (fun q => decide (2626≤q ∧ q%4=1 ∧ q.Prime)))" in canonical_h3,
                "Canonical prime-rank convention changed")
        receipt["canonical_parent"] = dict(canonical_binding, bytes=len(canonical), sha256=sha256(canonical),
            h3_definition=canonical_h3, h3_definition_sha256=sha256(canonical_h3.encode()),
            registered_mask=str(registered_mask), registered_mask_matches_numeric_source=True)
        receipt["read_only_semantic_definitions"] = {name: definition(numeric, name)
            for name in ("searchMode", "RowsClosed", "RowProofs")}
        single = re.search(r"^theorem single \(mode : Mode\).*?(?=\ndef verify)", numeric, re.M | re.S)
        require(single is not None, "Missing original test soundness theorem")
        receipt["original_single_soundness"] = single.group(0).strip()

        previous = json.loads((preflight / "prior-run/rows/ordinary-594-18593.json").read_text())
        command = json.loads((preflight / "prior-run/logs/CellOrdinary18593.compile.json").read_text())
        stdout = (preflight / "prior-run/logs/CellOrdinary18593.compile.stdout").read_bytes()
        stderr = (preflight / "prior-run/logs/CellOrdinary18593.compile.stderr").read_bytes()
        require(previous["index"] == 696 and previous["row"] == row and previous["verified"] is False and
                command["exit_code"] == 1 and sha256(stdout) == command["stdout_sha256"] and
                sha256(stderr) == command["stderr_sha256"], "Prior failure binding mismatch")
        require(b"(kernel) excessive memory consumption detected" in stdout,
                "Expected original failure diagnosis is absent")
        receipt["prior_original_run"] = {"verified": False, "run_id": 48910875871,
            "exit_code": command["exit_code"], "seconds": command["seconds"],
            "diagnosis": "Original full numeric theorem kernel reduction exceeded its Lean memory budget",
            "stdout_sha256": sha256(stdout), "stderr_sha256": sha256(stderr)}

        pilot_dir = HERE.parent / "attempt-packed-1"
        pilot_path = pilot_dir / "receipt.json"
        pilot = json.loads(pilot_path.read_text())
        require(pilot["status"] == "failed" and pilot["exit_code"] == 1 and
                sha256((pilot_dir / "Packed.lean").read_bytes()) == pilot["candidate_sha256"],
                "Failed pilot source/receipt binding mismatch")
        pilot_command = pilot["commands"][-1]
        require(pilot_command["label"] == "compile-packed" and pilot_command["exit_code"] == -9 and
                pilot_command["timed_out"] is False and pilot_command["memory_limit_hit"] is False,
                "Failed pilot was not the recorded external signal event")
        for kind in ("stdout", "stderr"):
            data = (pilot_dir / pilot_command[kind + "_path"]).read_bytes()
            require(data == b"" and sha256(data) == pilot_command[kind + "_sha256"],
                    "Changed failed-pilot output")
        receipt["failed_packed_pilot"] = {"receipt_sha256": sha256(pilot_path.read_bytes()),
            "candidate_sha256": pilot["candidate_sha256"], "verified": False,
            "exit_code": -9, "wall_seconds": pilot_command["wall_seconds"],
            "peak_sampled_rss_kib": pilot_command["peak_sampled_rss_kib"],
            "timed_out": False, "configured_memory_watchdog_fired": False,
            "stdout_bytes": 0, "stderr_bytes": 0,
            "diagnosis": "Terminated by external SIGKILL; external cause unknown. No internal Lean memory error was reported."}
        receipt["status"] = "source_bindings_verified_only"
        receipt["exit_code"] = 0
    except Exception as error:
        receipt["status"] = "failed"
        receipt["error"] = str(error)
        receipt["exit_code"] = 1
    receipt["finished_utc"] = dt.datetime.now(dt.timezone.utc).isoformat()
    output = HERE / "source-bindings.json"
    output.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": receipt["status"], "receipt": str(output), "error": receipt.get("error")}, indent=2))
    return receipt["exit_code"]


if __name__ == "__main__":
    raise SystemExit(main())
