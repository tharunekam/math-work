"""Render the five numerical Lean proofs with natural-number data only."""
from collections import Counter
import gzip
import json
import re

from compact_local import compress
from natural_codes import lean_table, natural_tables
from rankless_model import replace_references
from saturated_local import encode_saturated


def module_body(worker, module):
    source = (worker / "lean" / (module + ".lean")).read_text()
    prefix = "namespace W402\n"
    return source[source.index(prefix) + len(prefix):source.rindex("end W402")].strip()


def naturalize(worker, source, distances):
    digit_reader = module_body(worker, "NaturalDigitBlock")
    source = re.sub(r"def base64Digit\b[\s\S]*?(?=def leadingZeroBits)", "", source, count=1)
    automatic = tuple(distances) == (4,)
    if automatic:
        begin, end = source.index("def searchClosingCycle"), source.index("def decodeRanklessCell")
        source = source[:begin] + module_body(worker, "AutomaticLocalActions") + "\n\n" + source[end:]

    old = ("def decodeRanklessCell (bound idx basis : ℕ) (text : String) : "
           "SearchRow × List LocalWitness :=\n  let bits := readWord text")
    name = "decodeAutomaticBits" if automatic else "decodeRanklessBits"
    if source.count(old) != 1:
        raise ValueError("expected one common row decoder")
    source = source.replace(old, digit_reader + "\n\ndef " + name
                            + " (bound idx basis bits : ℕ) : SearchRow × List LocalWitness :=")
    if automatic:
        source = source.replace("let actions := ranklessActions", "let actions := automaticActions")
    for distance in distances:
        namespace = f"Erdos64BoundedCycles.LocalDistance{distance}"
        start = source.index("namespace " + namespace + "\n")
        end_marker = "end " + namespace + "\n"
        end = source.index(end_marker, start) + len(end_marker)
        section = source[start:end]
        pattern = r"private def cells : Array String := #\[([^\]]+)\]"
        match = re.search(pattern, section)
        if not match:
            raise ValueError("missing legacy row bank")
        if automatic:
            with gzip.open(worker / "search/certificates/near-distance4.json.gz", "rt") as stream:
                original = json.load(stream)
            data, _ = replace_references(original)
            counters = Counter()
            payload = [encode_saturated(i, row, counters, automatic_cycles=True)
                       for i, row in enumerate(data["rows"])]
            bases, words = compress(payload)
            base_source = re.search(r"private def bases : Array ℕ := #\[([^\]]+)\]", section)
            if [int(x, 16) for x in re.findall(r"0x[0-9a-f]+", base_source[1])] != bases:
                raise ValueError("automatic cycle selection changed a graph basis")
        else:
            words = [row for value in re.findall(r'"([A-Za-z0-9+/.]+)"', match[1])
                     for row in value.split(".")]
        items, offsets, blocks = natural_tables(words)
        tables = "\n\n".join((lean_table("itemTree", items), lean_table("offsetTree", offsets),
                              lean_table("digitBlocks", blocks, hexadecimal=True)))
        section = section[:match.start()] + tables + section[match.end():]
        old_lookup = '  let text := (((cells[k]?.getD "").splitOn ".")[i%32]?).getD ""'
        lookup = ("  let block := digitBlocks[i/64]?.getD (0,0)\n"
                  "  let bits := digitBlockRow itemTree offsetTree block (i%64)")
        section = section.replace(old_lookup, lookup).replace("decodeRanklessCell 21 i (bases[k]?.getD 0) text",
                                                              name + " 21 i (bases[k]?.getD 0) bits")
        if '"' in section:
            raise ValueError("legacy data remained in a mathematical file")
        source = source[:start] + section + source[end:]
    return source
