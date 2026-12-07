import argparse
import hashlib
import json
import pathlib
import subprocess
import time


def command(args, work):
    start = time.monotonic()
    result = subprocess.run(args, cwd=work, capture_output=True, text=True, encoding="utf-8")
    return {
        "command": [str(x) for x in args],
        "exit": result.returncode,
        "elapsed_s": round(time.monotonic() - start, 4),
        "stdout": result.stdout,
        "stderr": result.stderr,
    }


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("lean")
    parser.add_argument("verified")
    parser.add_argument("candidate")
    parser.add_argument("out")
    args = parser.parse_args()
    out = pathlib.Path(args.out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    verified = pathlib.Path(args.verified).read_bytes()
    assert git_blob(verified) == "52a456ba1927a6fa55f111906463e4155d004456"
    candidate = pathlib.Path(args.candidate).read_bytes()
    start = b"import WordCountChunked\n"
    assert candidate.startswith(start)
    data = verified.rstrip() + b"\n\n" + candidate[len(start):]
    assembled = out / "SharedWordFieldsStandalone.lean"
    assembled.write_bytes(data)
    version = command([args.lean, "--version"], out)
    assert version["exit"] == 0 and "version 4.33.1" in version["stdout"]
    result = command([args.lean, "-j", "1", assembled.name], out)
    expected = ["W844.SharedWordFields.chunk_eq", "W844.SharedWordFields.count_eq",
                "W844.SharedWordFields.boundedCount_eq"]
    receipt = {
        "version": version,
        "worker": subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
        "verified_source_blob": git_blob(verified),
        "candidate_blob": git_blob(candidate),
        "assembled_sha256": hashlib.sha256(data).hexdigest(),
        "original_result": result,
        "declarations": expected,
    }
    (out / "receipt.json").write_text(json.dumps(receipt, ensure_ascii=False, indent=2), encoding="utf-8")
    print(json.dumps({k: v for k, v in receipt.items() if k != "original_result"}, ensure_ascii=False))
    print(result["stdout"])
    print(result["stderr"])
    if result["exit"]:
        raise SystemExit(result["exit"])
    assert all(s in result["stdout"] for s in expected)
    assert "sorryAx" not in (result["stdout"] + result["stderr"])


if __name__ == "__main__":
    main()
