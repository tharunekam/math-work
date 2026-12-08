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


def fetch(relative, label, dest):
    attempts = []
    for host in ("https://lefttosolve.com", "https://www.lefttosolve.com"):
        url = host + relative
        fn = dest / (label + ".json")
        result = subprocess.run(["curl", "--silent", "--show-error", "--location", "--retry", "2", "--retry-delay", "1",
                                 "--connect-timeout", "8", "--max-time", "25", "--header", "Accept: application/json",
                                 "--output", str(fn), "--write-out", "%{http_code}", url], capture_output=True, text=True)
        raw = fn.read_bytes() if fn.exists() else b""
        event = {"url": url, "at": datetime.now(timezone.utc).isoformat(), "http": result.stdout, "exit": result.returncode,
                 "sha256": sha256(raw).hexdigest()}
        attempts.append(event)
        if result.returncode == 0 and result.stdout == "200":
            try:
                if isinstance(json.loads(raw), dict):
                    save(dest / (label + "-http.json"), attempts)
                    return raw
            except ValueError:
                pass
        event["detail"] = raw[:400].decode(errors="replace")
    save(dest / (label + "-http.json"), attempts)
    print("FILING_HTTP_FAILURE " + json.dumps(attempts), flush=True)
    return None


def main(manifest, verifier, archive, destination):
    from urllib.parse import urlencode
    inputs = json.loads(Path(manifest).read_bytes())
    out = Path(destination)
    out.mkdir(parents=True, exist_ok=True)
    spec = spec_from_file_location("signed_receipt", verifier)
    cert = module_from_spec(spec)
    spec.loader.exec_module(cert)
    keys = cert.fetch("https://github.com/tharunekam.keys")
    (out / "registered-keys.txt").write_bytes(keys)
    tip = subprocess.check_output(["gh", "api", "repos/lefttosolve2/open-math-agents/git/ref/heads/main",
                                  "--jq", ".object.sha"], text=True, timeout=30).strip()
    bodies = {}
    for row in inputs["targets"]:
        seq, ident = row["seq"], row["envelope"]
        event = {"seq": seq, "path": row["path"], "observed_at": datetime.now(timezone.utc).isoformat(), "canonical": tip}
        try:
            src = (Path(archive) / row["archive_path"]).read_bytes()
            assert sha1(b"blob " + str(len(src)).encode() + b"\0" + src).hexdigest() == row["blob"]
            assert sha256(src).hexdigest() == row["sha256"]
            event["canonical_blob"] = current_blob(row["path"], tip)
            receipt = fetch("/r/" + str(seq), "receipt-" + str(seq), out)
            if receipt:
                pub = json.loads(receipt)
                assert (pub["seq"], pub["path"], pub["entryHash"]) == (seq, row["path"], row["entry_hash"])
                event.update(receipt_state=pub["state"], receipt_sha256=sha256(receipt).hexdigest())
            if ident not in bodies:
                bodies[ident] = fetch("/api/submissions/" + ident, "envelope-" + ident, out)
            if receipt and bodies[ident]:
                event["verified"] = cert.verify(row, receipt, bodies[ident], keys)
                event["rejected"] = json.loads(bodies[ident]).get("rejected")
        except Exception as exc:
            event["error"] = str(exc)
        save(out / ("state-" + str(seq) + ".json"), event)
        print("FILING_SOURCE_STATE " + json.dumps(event), flush=True)
    paths = inputs["shorter_paths"]
    for name, endpoint, exclude in (("signed", "queue", None), ("other", "pending", "tharunekam"), ("publisher", "pending", "lefttosolve2")):
        params = {"view": "earliest", "paths": ",".join(paths)}
        if exclude:
            params["by"] = exclude
        raw = fetch("/api/" + endpoint + "?" + urlencode(params), "shorter-" + name, out)
        if raw:
            data = json.loads(raw)
            assert isinstance(data["earliest"], dict) and set(data["earliest"]) <= set(paths)
            assert endpoint != "queue" or data.get("live") is True
            print("SHORTER_AUTHORITY " + json.dumps({"view": name, "as_of": datetime.now(timezone.utc).isoformat(),
                  "path_count": len(paths), "raw_sha256": sha256(raw).hexdigest(), "body": data}), flush=True)


if __name__ == "__main__":
    main(*sys.argv[1:])
