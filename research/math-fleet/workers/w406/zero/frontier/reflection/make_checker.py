"""Embed W114's original reflection checker and its soundness theorem with a typed cut interface."""
from pathlib import Path
import hashlib
import re
import sys

original, output = map(Path, sys.argv[1:])
data = original.read_bytes()
if hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() != "82d732ecd5aeb21662f95f356ddbd4768f6779de":
    raise ValueError("unexpected W114 theorem source")
text = data.decode()
section = text[text.index("private def primList"):text.index("private lemma prim_eq")]
section = re.sub(r"\blemma\b", "theorem", section)
bridge = Path(__file__).with_name("VerifiedCut.lean").read_text()
output.parent.mkdir(parents=True, exist_ok=True)
output.write_text('import Init\n\nlocal notation "ℕ" => Nat\n\nnamespace MathFleet.W114.ZeroThree\n\n' + section + "\n" + bridge)
