"""Install the checked two-edge and saturated-child sweep in the pinned W402 candidate."""
import argparse
from hashlib import sha256
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("source", type=Path)
parser.add_argument("output", type=Path)
args = parser.parse_args()
data = args.source.read_bytes()
variants = {
    "ee798cc234ec461bfe616ca862c34eaa2f72d8f18671c373562e0c6093d3e89e": "scalar",
    "2a18386dfc784f810553f06d42f508d3ef456eee6ef856481448d8dde2e92fde": "window",
}
variant = variants.get(sha256(data).hexdigest())
if variant is None:
    raise ValueError("unexpected original packet source")
source = data.decode()
core = (Path(__file__).resolve().parent / "CheckPruned.lean").read_text()
ending = "end W402.EndpointMasks"
begin = "def removeLast "
insert = "/-- Endpoints obtainable through one eligible intermediate."
original_body = source[source.index(begin):source.index(ending, source.index(begin))].strip()
checked_body = core[core.index(begin):core.index(insert)].strip()
if original_body != checked_body:
    raise ValueError("the original row sweep diverges from the kernel-checked declaration")
helper = core[core.index(insert):core.index(ending)].strip()
changes = [
    ("def sweepRowsDepth ", helper + "\n\ndef sweepRowsDepth "),
    ("if depth < size then sweepRows neighbors masks depth start (2^start) active else active",
     "if depth < size then sweepPruned neighbors masks depth start (2^start) active else active"),
    ("  simp only [sweepRowsAll, sweepRowsDepth, sweepAll, sweepDepth, sweepRows_eq neighbors masks rows]",
     "  have covers (v t : Nat) := (rows v t).mpr\n"
     "  simp only [sweepRowsAll, sweepRowsDepth, sweepAll, sweepDepth, "
     "sweepPruned_eq_rows neighbors masks covers, sweepRows_eq neighbors masks rows]"),
]
for before, after in changes:
    if source.count(before) != 1:
        raise ValueError("missing unique substitution: " + before)
    source = source.replace(before, after)
final = source.encode()
if len(final) > 512 * 1024:
    raise ValueError(f"{variant} packet requires {len(final)} bytes, exceeding the source allowance")
args.output.write_bytes(final)
print(variant, len(final), sha256(final).hexdigest())
