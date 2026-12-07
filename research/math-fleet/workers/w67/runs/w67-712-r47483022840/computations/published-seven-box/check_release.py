"""Cross-check the tight box columns with the release's ordered-root routines."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

root = Path(sys.argv[1]).resolve()
revision = "28b83b6f215cb886d2abdc89b33fdae3f17a7e3f"
if subprocess.check_output(["git", "-C", str(root), "rev-parse", "HEAD"], text=True).strip() != revision:
    raise ValueError("release revision mismatch")
raw = (root / "certificate/K4_turan_order7_certificate.json").read_bytes()
if hashlib.sha256(raw).hexdigest() != "36f31cb3e30fa353c83a4a23b20cfed5846594d9983cd4f881ec7cf4cdc18625":
    raise ValueError("certificate hash mismatch")
cert = json.loads(raw)
sys.path.insert(0, str(root / "search"))
import exactify_five_root as release

_, edges, squares, stat = release.rebuild_components(cert)
roots = [release.root_gram(cert, sigma) for sigma in (0, 1)]
_, five = release.validate_arithmetic(cert)
folder = Path(__file__).resolve().parent
rows = json.loads((folder / "prices.json").read_text())
margin = json.loads((folder / "margin.json").read_text())
expected = {mask: int(v) for mask, _, v in rows}
peaks = {int(r["largest_column"]) for r in margin["by_box_count"].values()}
masks = {m for m, v in expected.items() if v in peaks}
masks.update(margin["multiplicity_minimizers"] + margin["minimum_gap_witnesses"])
checks = {}
for mask in sorted(masks):
    base = release.components_at(mask, cert, (edges, squares, stat), roots)
    extra = release.five_at(mask, five)
    actual = sum(map(int, base)) + sum(map(int, extra.values()))
    if actual != expected[mask]:
        raise ValueError(f"published implementation disagrees at {mask}")
    checks[mask] = str(actual)
print(json.dumps(dict(revision=revision, verified_tight_columns=checks)))
