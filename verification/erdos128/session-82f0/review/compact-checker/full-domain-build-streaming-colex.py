"""Separate streaming/colex draft; never overwrites the frozen v2 or stream v1."""
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1].parents[2]
SOURCE = REPO / "lemmas/E128Session82f0/Compact/NumericStreaming.lean"
TARGET = REPO / "lemmas/E128Session82f0/Compact/NumericStreamingColex.lean"
PIN = "8cfa7bd5278dfb007ae30915d2d43274d6aecbb4ddefcef0f2f4a891c73fbf98"
sha = lambda b: hashlib.sha256(b).hexdigest()

COLEX = r'''/-- Descending colex unranking needs one binomial computation and at most
91 recurrence steps. The reconstructed leaf still has to pass CheckLeaf. -/
def unrankMask (count rank : ℕ) : ℕ := Id.run do
  let mut remaining := rank
  let mut needed := count
  let mut capacity := chooseSmall 91 count
  let mut mask := 0
  for step in [0:91] do
    if 0 < needed then
      let n := 91 - step
      let below := capacity * (n - needed) / n
      if remaining < below then
        capacity := below
      else
        mask := mask + 2^(n - 1)
        remaining := remaining - below
        capacity := capacity * needed / n
        needed := needed - 1
  return mask

'''


def main():
    raw = SOURCE.read_bytes()
    assert sha(raw) == PIN
    source = raw.decode("utf-8")
    i, j = source.index("def unrankMask"), source.index("structure RawDual")
    text = source[:i] + COLEX + source[j:]
    text = text.replace("E128Session82f0.Compact.NumericStreaming", "E128Session82f0.Compact.NumericStreamingColex")
    TARGET.write_bytes(text.encode("utf-8"))
    record = {
        "status": "SEPARATE_STREAMING_AND_COLEX_DRAFT_UNCOMPILED",
        "input_path": str(SOURCE.relative_to(REPO)), "input_sha256": PIN,
        "output_path": str(TARGET.relative_to(REPO)),
        "output_bytes": len(text.encode()), "output_sha256": sha(text.encode()),
        "only_algorithm_change": "unrankMask descending binomial recurrence",
        "binomial_initializations_per_mask": 1, "maximum_recurrence_steps_per_mask": 91,
        "frame_and_numeric_payload_changed": False,
        "final_checktree_still_mandatory": True,
        "no_measured_kernel_speedup_claim": True,
        "script_sha256": sha(Path(__file__).read_bytes()),
    }
    out = HERE / "full-domain-streaming-colex-generation.json"
    out.write_bytes((json.dumps(record, sort_keys=True, indent=2) + "\n").encode())
    print(json.dumps({"bytes": record["output_bytes"], "sha256": record["output_sha256"],
                      "manifest_sha256": sha(out.read_bytes())}))


if __name__ == "__main__":
    main()
