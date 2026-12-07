"""Stage the independently verified modules and the stock one-file submission."""
from hashlib import sha256
from pathlib import Path

base = Path(__file__).resolve().parent
target = "Erdos107.erdos_107.R2.H2.R1.H2.R1.H1"
imports = "import OMAReductions.R_Erdos107_erdos_107_R2_H2_R1_H2_R1\nimport Mathlib\n"


def without_imports(text):
    return "\n".join(line for line in text.splitlines() if not line.startswith("import ")).strip()


geometry = without_imports((base / "EightGeometry.lean").read_text())
formula = without_imports((base / "EightBase.lean").read_text())
body = (base / "CertificateBody.lean.inc").read_text().strip()
certificate = f"namespace OMA.Pentagon8\nopen Std.Sat Std.Tactic.BVDecide\n\n{body}\n\nend OMA.Pentagon8"
(base / "EightCertificate.lean").write_text("import EightBase\n\n" + certificate + "\n")
registered = without_imports((base / "EightTarget.lean").read_text())
submission = "\n\n".join((imports.strip(), geometry, formula, certificate, registered)) + "\n"
destination = base / "proofs" / (target + ".lean")
destination.parent.mkdir(exist_ok=True)
destination.write_text(submission)
print(f"{destination.name} {len(submission.encode())} bytes {sha256(submission.encode()).hexdigest()}")
