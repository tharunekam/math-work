"""Exercise the staged Bash checkout gates against exact sources in a temporary Git repository."""

from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
PARENT = "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R3.H2.R1"
SOURCES = [
    (f"reductions/{PARENT}.lean", "reduction.git-source",
     "eb7a392185dd8bc0fac9ebd6f2108fc209096e52",
     "5f184c88778fab03715bf7a236194b8a49f11350a1d6acbb6ba445a9546f85bb"),
    (f"proofs/{PARENT}.H1.lean", "proof.git-source",
     "6327820f6f6e424e8b5b9cb9d2b104f330d5d4eb",
     "f116b82e9e90e0c8e3616f55f580397c856f351ce3f456323315c37357f71b20"),
]


def git_blob(data):
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def source_gate(script):
    start = script.index("verify() {\n")
    end = script.index('  python3 -I tools/proof_checkout.py "$file"', start)
    return script[start:end] + "}\n"


def main():
    original = (HERE / "original-check.sh").read_text()
    patched = (HERE / "check.sh").read_text()
    configure_start = patched.rindex('test -z "$(git status --porcelain)"', 0,
                                    patched.index("git config --local core.autocrlf false"))
    configure = patched[configure_start:
                        patched.index('python3 -I - "$request_dir/request.json"')]
    pins_start = patched.index('python3 -I - "$request_dir/request.json"')
    pins_end = patched.index("python3 -I -c 'import json;", pins_start)
    pins_gate = patched[pins_start:pins_end]
    report = {"session": "sess-20261210-0029-91b7", "kind": "synthetic_git_checkout_regression",
              "script_sha256": sha256(patched.encode()).hexdigest(), "commands": [], "sources": []}

    def record(argv, cwd, env=None, expected=0):
        result = subprocess.run(argv, cwd=cwd, env=env, capture_output=True, text=True)
        report["commands"].append({"argv": list(map(str, argv)), "exit": result.returncode,
                                   "stdout": result.stdout, "stderr": result.stderr})
        if expected == 0:
            assert result.returncode == 0, report["commands"][-1]
        else:
            assert result.returncode != 0, report["commands"][-1]
        return result.stdout.strip()

    with tempfile.TemporaryDirectory(prefix="byte-check-", dir=HERE) as folder:
        root = Path(folder)
        repo, results, request_dir = (root / name for name in ("repo", "results", "request"))
        for directory in (repo, results, request_dir):
            directory.mkdir()

        def git(*args):
            return record(["git", *args], repo)

        git("init", "-q")
        git("config", "user.name", "Checkout byte regression")
        git("config", "user.email", "checkout-byte-regression@example.invalid")
        git("config", "core.autocrlf", "false")
        git("config", "core.safecrlf", "false")
        tool_pins = {}
        for name in json.loads((HERE / "request-additions.json").read_text())["checker_blobs"]:
            path = repo / name
            path.parent.mkdir(exist_ok=True)
            data = ("fixture for " + name + "\n").encode()
            path.write_bytes(data)
            tool_pins[name] = git_blob(data)
        git("add", "tools")
        git("commit", "-qm", "Synthetic checker fixture")
        base = git("rev-parse", "HEAD")
        commits = []
        for name, source, blob, digest in SOURCES:
            data = (HERE / source).read_bytes()
            assert git_blob(data) == blob
            assert sha256(data).hexdigest() == digest
            report["sources"].append({"path": name, "bytes": len(data), "git_blob": blob, "sha256": digest})
            path = repo / name
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(data)
            git("add", name)
            git("commit", "-qm", "Synthetic exact source addition")
            commits.append(git("rev-parse", "HEAD"))

        env = {**os.environ, "BASE": base, "result": str(results), "request_dir": str(request_dir)}
        source_args = [value for no, row in enumerate(SOURCES, 1)
                       for value in (str(no), row[0], row[2], row[3], commits[no - 1])]
        invocation = 'verify "$1" "$2" "$3" "$4" module theorem "$5" target\n'
        invocation += 'verify "$6" "$7" "$8" "$9" module theorem "${10}" target\n'

        # The historical filtered blob gate passes even when checkout produces CRLF bytes.
        git("config", "core.autocrlf", "true")
        git("config", "core.eol", "crlf")
        git("checkout", "--quiet", "--detach", base)
        record(["bash", "-c", "set -euo pipefail\n" + source_gate(original) + invocation,
                "original", *source_args], repo, env, expected=1)
        source = repo / SOURCES[0][0]
        raw = source.read_bytes()
        filtered = git("hash-object", str(source))
        unfiltered = git("hash-object", "--no-filters", str(source))
        assert filtered == SOURCES[0][2]
        assert unfiltered != filtered
        assert raw == (HERE / SOURCES[0][1]).read_bytes().replace(b"\n", b"\r\n")
        report["original_failure"] = {"filtered_git_blob": filtered, "raw_git_blob": unfiltered,
                                      "raw_sha256": sha256(raw).hexdigest(), "bytes": len(raw)}

        # Run the actual repaired checkout and source gates twice, covering a retry.
        for attempt in range(2):
            git("checkout", "--quiet", "--detach", commits[-1])
            body = "set -euo pipefail\n" + configure + source_gate(patched) + invocation
            record(["bash", "-c", body, "repaired", *source_args], repo, env)
            for name, source, blob, digest in SOURCES:
                assert (repo / name).read_bytes() == (HERE / source).read_bytes()
            assert not git("status", "--porcelain")

        # Both independent source pins still reject incorrect expected values.
        for index in (2, 3):
            wrong = list(source_args)
            wrong[index] = "0" * len(wrong[index])
            record(["bash", "-c", body, "wrong-source-pin", *wrong], repo, env, expected=1)

        # Any later line-ending conversion is detected by the unfiltered blob gate.
        git("config", "core.autocrlf", "true")
        git("checkout", "--quiet", "--detach", base)
        record(["bash", "-c", "set -euo pipefail\n" + source_gate(patched) + invocation,
                "converted-source", *source_args], repo, env, expected=1)

        # The trusted statement guard is mandatory and all tool bytes are bound to HEAD.
        record(["bash", "-c", "set -euo pipefail\n" + configure], repo, env)
        request = {"base": base, "checker_blobs": tool_pins}
        (request_dir / "request.json").write_text(json.dumps(request))
        record(["bash", "-c", pins_gate], repo, env)
        omitted = {key: value for key, value in tool_pins.items() if key != "tools/oma_guard.lean"}
        (request_dir / "request.json").write_text(json.dumps({"base": base, "checker_blobs": omitted}))
        record(["bash", "-c", pins_gate], repo, env, expected=1)
        (request_dir / "request.json").write_text(json.dumps(request))
        guard = repo / "tools/oma_guard.lean"
        guard.write_bytes(guard.read_bytes().replace(b"\n", b"\r\n"))
        record(["bash", "-c", pins_gate], repo, env, expected=1)
        # A dirty preexisting checkout is rejected before indexed bytes are restored.
        altered = guard.read_bytes()
        record(["bash", "-c", "set -euo pipefail\n" + configure], repo, env, expected=1)
        assert guard.read_bytes() == altered

    record(["bash", "-n", str(HERE / "check.sh")], HERE)
    report["passed"] = True
    (HERE / "checkout-byte-checks.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"passed": True, "sources": report["sources"], "original_failure": report["original_failure"],
                      "receipt": str(HERE / "checkout-byte-checks.json")}))


if __name__ == "__main__":
    main()
