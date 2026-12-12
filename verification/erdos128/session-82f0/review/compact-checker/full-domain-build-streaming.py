"""Create a separate pure streaming reader without changing the frozen codec.

Only input Reader/readBit/align/decodePacket change. The frame, parser,
reconstruction, signed systems, and mandatory CheckTree remain unchanged.
"""
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
OWNED = HERE.parents[1]
REPO = OWNED.parents[2]
SOURCE = REPO / "lemmas/E128Session82f0/Compact/NumericEncoding.lean"
TARGET = REPO / "lemmas/E128Session82f0/Compact/NumericStreaming.lean"
SOURCE_PIN = "7fa63761720645ee5f870b34ba909722e9f6912b900e3d8018e314e4dfd4fc5c"
sha = lambda b: hashlib.sha256(b).hexdigest()

READER = r'''structure Reader where
  blocks : List ℕ
  value : ℕ := 0
  blockBytes : ℕ := 0
  byte : ℕ := 0
  byteBits : ℕ := 0
  pos : ℕ := 0
  limit : ℕ
  valid : Bool := true

/-- Retain only one partially consumed block and byte. No frame-sized array is
constructed or indexed. Numeric blocks have exactly 4096 little-endian bytes. -/
def refill (r : Reader) : Reader :=
  if 0 < r.byteBits then r
  else if 0 < r.blockBytes then
    { r with value := r.value / 256, blockBytes := r.blockBytes - 1
             byte := r.value % 256, byteBits := 8 }
  else
    match r.blocks with
    | [] => { r with valid := false }
    | block :: rest =>
        { r with blocks := rest, value := block / 256, blockBytes := 4095
                 byte := block % 256, byteBits := 8 }

def readBit (r : Reader) : ℕ × Reader :=
  if r.valid && decide (r.pos < r.limit) then
    let next := refill r
    if next.valid then
      (next.byte % 2,
        { next with byte := next.byte / 2, byteBits := next.byteBits - 1
                    pos := next.pos + 1 })
    else (0, next)
  else (0, { r with valid := false })

'''

ALIGN = r'''def align : StateM Reader Unit := do
  let r ← get
  let (_, next) := bitsAux ((8 - r.pos % 8) % 8) r
  set next

'''

DECODE = r'''/-- E12N magic and a little-endian body length are consumed by the same
streaming reader. Explicit length retains high zero bytes of the final block. -/
def decodePacket (length : ℕ) (blocks : Array ℕ) : Packet :=
  let reader : Reader := { blocks := blocks.toList, limit := length * 8 }
  let (magic, next) := bitsAux 32 reader
  let (bodySize, ready) := bitsAux 32 next
  let frameGood := ready.valid && decide (8 ≤ length ∧ bodySize + 8 = length) &&
    (magic == 0x4e323145)
  (readPacket { ready with valid := frameGood }).1

'''


def replace_region(text, start, end, replacement):
    i, j = text.index(start), text.index(end)
    assert i < j
    return text[:i] + replacement + text[j:]


def main():
    raw = SOURCE.read_bytes()
    assert sha(raw) == SOURCE_PIN
    source = raw.decode("utf-8")
    text = replace_region(source, "structure Reader where\n", "def bitsAux", READER)
    text = replace_region(text, "def align :", "def invalidate", ALIGN)
    text = replace_region(text, "/-- Numeric-only input.", "structure Codebook", "")
    text = replace_region(text, "/-- The numeric frame has E12N", "def emptyLeaf", DECODE)
    text = text.replace("E128Session82f0.Compact.NumericEncoding", "E128Session82f0.Compact.NumericStreaming")
    text = text.replace("This draft has not yet passed strict compilation or kernel replay.",
        "Separate streaming-reader draft; strict compilation and kernel replay are pending.")
    assert "blocksToBytes" not in text and "r.bytes" not in text
    assert chr(34) not in text
    TARGET.write_bytes(text.encode("utf-8"))
    # Exact unchanged regions bind the large parser and theorem-facing construction.
    regions = [
        ("def bitsAux", "def align"),
        ("def invalidate", "structure Codebook"),
        ("structure Codebook", "/-- E12N magic"),
        ("def emptyLeaf", "\nend E128Session82f0.Compact.NumericStreaming"),
    ]
    out = {
        "status": "SEPARATE_STREAMING_READER_DRAFT_UNCOMPILED",
        "input_path": str(SOURCE.relative_to(REPO)), "input_sha256": sha(raw),
        "output_path": str(TARGET.relative_to(REPO)),
        "output_bytes": len(text.encode()), "output_sha256": sha(text.encode()),
        "byte_array_materialization": False,
        "per_bit_frame_array_indexing": False,
        "per_byte_large_nat_division": 256,
        "per_bit_small_byte_division": 2,
        "array_input_converted_to_list_once": True,
        "frame_and_numeric_payload_changed": False,
        "successful_parse_geometry_and_checktree_semantics_changed": False,
        "invalid_input_still_requires_final_checktree": True,
        "remaining_parser_dictionary_and_leaf_arrays_unchanged": True,
        "no_measured_kernel_speedup_claim": True,
        "script_sha256": sha(Path(__file__).read_bytes()),
    }
    # Compare the parser and construction literally with the frozen implementation.
    assert text[text.index("structure Codebook"):text.index("/-- E12N magic")] == source[source.index("structure Codebook"):source.index("/-- The numeric frame has E12N")]
    assert text[text.index("def emptyLeaf"):text.index("\nend E128Session82f0.Compact.NumericStreaming")] == source[source.index("def emptyLeaf"):source.index("\nend E128Session82f0.Compact.NumericEncoding")]
    out["exact_same_parser_region_sha256"] = sha(text[text.index("structure Codebook"):text.index("/-- E12N magic")].encode())
    out["exact_same_construction_region_sha256"] = sha(text[text.index("def emptyLeaf"):text.index("\nend E128Session82f0.Compact.NumericStreaming")].encode())
    manifest = HERE / "full-domain-streaming-generation.json"
    manifest.write_bytes((json.dumps(out, sort_keys=True, indent=2) + "\n").encode())
    print(json.dumps({"source": out["output_path"], "bytes": out["output_bytes"],
                      "sha256": out["output_sha256"], "manifest_sha256": sha(manifest.read_bytes())}))


if __name__ == "__main__":
    main()
