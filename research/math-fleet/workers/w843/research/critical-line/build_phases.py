"""Generate the checked large-scale phase statements in the canonical author's original scopes."""
from hashlib import sha1, sha256
from pathlib import Path
import sys


original, additions, output = (Path(p) for p in sys.argv[1:])
source = original.read_bytes()
if sha1(b"blob " + str(len(source)).encode() + b"\0" + source).hexdigest() != "1ed0f3d4a093f1457941130b286ca4496f2b0c12":
    raise ValueError("canonical source identity differs")
data = source.decode()
first_import = "import OMAReductions.R_Erdos687_erdos_687_parts_iii_R4\n"
if not data.startswith(first_import):
    raise ValueError("first import differs")
marker = "lemma ᾙ {τ:ℝ}"
if data.count(marker) != 1:
    raise ValueError("canonical dyadic lemma boundary differs")
prefix = data[len(first_import):data.index(marker)]
raw = (prefix + additions.read_text() + "\nend É\nend\n").encode()
if sha256(raw).hexdigest() != "4ce013d575e20f790900bf5fe46006182250e035838b2f2bb05bb6d81911df07":
    raise ValueError("generated first- and second-derivative module differs")
output.write_bytes(raw)
print("canonical phases", len(raw), sha256(raw).hexdigest())
