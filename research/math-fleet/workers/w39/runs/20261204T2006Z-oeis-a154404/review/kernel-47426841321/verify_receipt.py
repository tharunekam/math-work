"""Independently verify the original archived rough73 kernel artifact and logs."""
from pathlib import Path, PurePosixPath
import hashlib
import io
import json
import re
import zipfile


here = Path(__file__).resolve().parent
raw = (here / "artifact.zip").read_bytes()
assert len(raw) == 121873
assert hashlib.sha256(raw).hexdigest() == "fb5ec0bd18a9cacc770e085490bdede60b48d23d193f31a37638636b5e036863"
archive = zipfile.ZipFile(io.BytesIO(raw))
names = archive.namelist()
assert len(names) == len(set(names)) == 76
for name in names:
    path = PurePosixPath(name)
    assert not path.is_absolute() and ".." not in path.parts
    assert archive.read(name) == (here / "artifact" / path).read_bytes()
result = json.loads(archive.read("result.json"))
assert result["status"] == "kernel_checked"
assert not result["full_conjecture_proved"] and not result["submitted"]
assert result["formal_commit"] == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
assert result["mathlib_commit"] == "0df444a360eaa60ab8c11dca51a86af692955474"
assert "4.33.1" in result["toolchain"] and "819816b2e0a3" in result["toolchain"]
assert result["threshold"] == "49807516614308"
assert result["prime_limit"] == 73 and result["number_of_distinct_shifts"] == 3
assert len(result["commands"]) == 37
for stage in result["commands"]:
    assert stage["status"] == "passed" and stage["exit_code"] == 0
    log = archive.read(Path(stage["label"]).name + ".log")
    assert len(log) == stage["log_bytes"]
    assert hashlib.sha256(log).hexdigest() == stage["log_sha256"]
for filename, digest in {**result["generated_sha256"], **result["helper_sha256"]}.items():
    assert hashlib.sha256(archive.read(filename)).hexdigest() == digest
assert result["helper_sha256"]["RoughFamily.lean"] == "ef657619107e7c9e89adfc655a68ac442b66c88ae43b82163f7527c45d6ad2f0"
assert result["helper_sha256"]["RoughUnion.lean"] == "ddde49273d32d1864e05a0438401418145eb148eda3d739dee074d0978ed7659"
for filename in ("ResidualCertificate.lean", "BoundedCount.lean"):
    assert hashlib.sha256(archive.read(filename)).hexdigest() == result["input_sha256"][filename]
statement = archive.read("OMAStatements/S_oeis_a154404.lean")
assert hashlib.sha256(statement).hexdigest() == "dd2b62d76275db92db5a5f150f6e3249b5ce27e7f0479886f5c84f03936a1c29"
audit = archive.read("Audit.log").decode()
assert len(result["axioms"]) == 35
for name, axioms in result["axioms"].items():
    matches = re.findall("'" + re.escape(name) + r"' (depends on axioms: \[[^\]]*\]|does not depend on any axioms)", audit)
    assert len(matches) == 1
    values = re.search(r"\[([^\]]*)\]", matches[0])
    actual = sorted(v.strip() for v in values[1].split(",") if v.strip()) if values else []
    assert actual == axioms and set(actual) <= {"propext", "Classical.choice", "Quot.sound"}
for name in names:
    if not name.endswith(".lean") or name in ("Audit.lean", "OMAStatements/S_oeis_a154404.lean"):
        continue
    assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", archive.read(name).decode())
receipt = json.loads((here / "RECEIPT.json").read_text())
assert receipt["execution_commit"] == "b669d93bf63743b50626b1f1ce2f8da37c7c3e94"
assert receipt["job_log_sha256"] == hashlib.sha256((here / "job.log").read_bytes()).hexdigest()
print(json.dumps({"status": "passed", "artifact_members": 76, "compiler_commands": 37,
                  "axiom_reports": 35, "full_conjecture_proved": False}, indent=2))
