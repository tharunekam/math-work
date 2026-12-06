"""Audit the generic clipped-sum bridge from all eight corresponding candidate files."""
import hashlib
import json
import re


def public_bridge(worker, formal, results, command, record, save):
    base = worker / "components-partitioned"
    rows = json.loads((base / "checkpoint-sources.json").read_text(encoding="utf-8"))["files"]
    pieces = []
    inputs = []
    for row in rows:
        if not row["target"].startswith("proofs/"):
            continue
        data = (base / row["target"]).read_bytes()
        assert hashlib.sha256(data).hexdigest() == row["sha256"]
        source = data.decode("utf-8")
        begin = "section\nnamespace H2Seg\n"
        end = "end H2MiddleChain\nend\n"
        prefix = "section\nopen Finset ArithmeticFunction H2Masks H2MiddleRange H2MiddleTotal H2MiddleSweep\n"
        close = "end PublicPrefix\nend\n"
        common = source[source.index(begin):source.index(end) + len(end)]
        # The two numeric sorting examples are unused by the generic declarations.
        pattern = (r"set_option maxRecDepth 200000 in\n"
                   r"def sortedB(?:22301|31110)[^\n]+\n"
                   r"theorem sorted(?:22301|31110)[^\n]+\n")
        common, count = re.subn(pattern, "", common)
        assert count == 1
        start = source.index(prefix)
        block = common + "\n" + source[start:source.index(close, start) + len(close)]
        pieces.append(block)
        inputs.append({"path": row["target"], "blob": row["blob"], "sha256": row["sha256"],
                       "bridge_sha256": hashlib.sha256(block.encode()).hexdigest()})
    assert len(pieces) == 8 and len(set(pieces)) == 1
    names = ["W844PublicBridge.PublicPrefix." + n for n in ("rough_iff", "sign_eq", "part_eq_state")]
    src = ("import Mathlib\n\n/-!\n# Public clipped special-leaf sums\n\n"
           "The segmented sieve is due to @tushargupta-hy and the clipped sum bridge to @tharunekam.\n-/\n"
           "\nnamespace W844PublicBridge\n" + pieces[0] + "\nend W844PublicBridge\n" +
           "\n".join("#print axioms " + n for n in names) + "\n")
    target = formal / "W844PublicBridge.lean"
    target.write_text(src, encoding="utf-8")
    code = command("public-bridge", ["lake", "env", "lean", "-j1", "-M", "5200", "--json", target.name], 900)
    messages = []
    for line in (results / "public-bridge.stdout").read_text(encoding="utf-8", errors="replace").splitlines():
        try:
            messages.append(json.loads(line))
        except ValueError:
            continue
    errors = [m for m in messages if m.get("severity") == "error"]
    reports = []
    for name in names:
        text = next((m["data"] for m in messages if m.get("severity") == "information"
                     and "'" + name + "'" in m.get("data", "")), "")
        match = re.search(r"depends on axioms:\s*\[([^\]]*)\]", text)
        axioms = {a.strip() for a in match[1].split(",") if a.strip()} if match else set()
        reports.append({"name": name, "report": text, "axioms": sorted(axioms),
                        "accepted": (bool(match) or "does not depend on any axioms" in text)
                                    and axioms <= {"propext", "Classical.choice", "Quot.sound"}})
    accepted = code == 0 and not errors and all(row["accepted"] for row in reports)
    record("public-bridge.audit.json", {"accepted": accepted, "scope": "Three generic theorems only",
           "inputs": inputs, "standalone_sha256": hashlib.sha256(src.encode()).hexdigest(),
           "errors": errors, "reports": reports})
    save("public-bridge")
    return accepted
