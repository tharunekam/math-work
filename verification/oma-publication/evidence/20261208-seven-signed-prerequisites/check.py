"""Check the seven signed prerequisites against their actual Lean bytes and current public entries."""

from datetime import datetime, timezone
from hashlib import sha1, sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import re
import subprocess
import sys


def save(path, value):
    path.write_text(json.dumps(value, indent=2, ensure_ascii=True) + "\n", encoding="utf-8")


def current_blob(path, revision):
    command = ["gh", "api", "--method", "GET", "repos/lefttosolve2/open-math-agents/contents/" + path,
               "-f", "ref=" + revision, "--jq", ".sha"]
    result = subprocess.run(command, capture_output=True, text=True, timeout=30)
    if result.returncode != 0:
        if "HTTP 404" in result.stderr:
            return None
        raise ValueError("canonical file could not be read: " + result.stderr[-300:])
    sha = result.stdout.strip()
    if not re.fullmatch(r"[0-9a-f]{40}", sha):
        raise ValueError("invalid canonical blob")
    return sha


def main(manifest, verifier, checkout, history, dest):
    targets = json.loads(Path(manifest).read_text(encoding="utf-8"))["targets"]
    historical = json.loads(Path(history).read_text(encoding="utf-8"))["ancestors"]
    assert len(targets) == len(historical) == 7 and sum(row["blocked"] for row in targets) == 52
    spec = spec_from_file_location("signed_receipt", verifier)
    cert = module_from_spec(spec)
    spec.loader.exec_module(cert)
    out = Path(dest)
    out.mkdir(parents=True, exist_ok=True)
    public_keys = cert.fetch("https://github.com/tharunekam.keys")
    (out / "public-keys.txt").write_bytes(public_keys)
    tip = subprocess.check_output(["gh", "api", "repos/lefttosolve2/open-math-agents/git/ref/heads/main",
                                  "--jq", ".object.sha"], text=True, timeout=30).strip()
    assert re.fullmatch(r"[0-9a-f]{40}", tip)
    envelopes, results = {}, []
    for row in targets:
        event = {"seq": row["seq"], "path": row["path"], "affected": row["blocked"],
                 "observed_at": datetime.now(timezone.utc).isoformat(), "canonical": tip}
        try:
            raw = (Path(checkout) / row["archive_path"]).read_bytes()
            assert sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == row["blob"]
            assert sha256(raw).hexdigest() == row["sha256"]
            historical_entry = historical[row["path"]]
            assert historical_entry["earliest_signed"]["seq"] == row["seq"]
            assert historical_entry["earliest_signed"]["git_blob"] == row["blob"]
            assert historical_entry["earliest_signed"]["entry_hash"] == row["entry_hash"]
            identifier = row["envelope"]
            assert historical_entry["envelope"]["id"] == identifier and re.fullmatch(r"[0-9a-f]{24}", identifier)
            if identifier not in envelopes:
                envelopes[identifier] = cert.fetch(cert.SITE + "/api/submissions/" + identifier)
                (out / (identifier + ".json")).write_bytes(envelopes[identifier])
            receipt = cert.fetch(cert.SITE + "/r/" + str(row["seq"]))
            (out / f"receipt-{row['seq']}.json").write_bytes(receipt)
            checked = cert.verify(row, receipt, envelopes[identifier], public_keys)
            assert checked["sequence"] == row["seq"] and checked["entry_hash"] == row["entry_hash"]
            parsed = json.loads(envelopes[identifier])
            entry = next(x for x in parsed["receipts"] if x["seq"] == row["seq"])
            event.update(signed=checked, entry=entry, receipt=json.loads(receipt),
                         envelope_status=parsed.get("status"), envelope_state=parsed.get("state"))
            event["canonical_blob"] = current_blob(row["path"], tip)
        except Exception as exc:
            event["error"] = str(exc)
        results.append(event)
        print("SIGNED_DEPENDENCY " + json.dumps(event, ensure_ascii=True), flush=True)
    save(out / "current-status.json", {"canonical": tip, "observations": results})
    return int(any("error" in event for event in results))


if __name__ == "__main__":
    raise SystemExit(main(*sys.argv[1:]))
