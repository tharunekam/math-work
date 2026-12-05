"""Attach the directional-rigidity consequence to the catalog scalar law combined proof."""
from pathlib import Path
import hashlib,json
p=Path(__file__).resolve().parent
src=(p/"RegisteredFixedProductRaw.lean").read_text()
src=src.replace("import OMAStatements.S_arxiv_2609_07551",
    "import OMAReductions.R_arxiv_2609_07551_R1_H2_R1_H2_R1_H1_R1",1)
src=src.replace("private def tensorMap (d", "def tensorMap (d",1)
src+=(p/"registered_polynomial_rigidity.lean.inc").read_text()
(p/"RegisteredDirectionalRigidity.lean").write_text(src)
print(json.dumps(dict(bytes=len(src.encode()),sha256=hashlib.sha256(src.encode()).hexdigest())))
