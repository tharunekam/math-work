"""Assemble an isolated elaboration test from the unmodified donor dependency prefix."""
import pathlib
import re
import sys

lane = int(sys.argv[1])
donor_path, output_path = map(pathlib.Path, sys.argv[2:])
donor = donor_path.read_text()
root = pathlib.Path(__file__).parent
index = lane - 2

def span(text, namespace):
    start = text.index("namespace " + namespace + "\n")
    left = text.rindex("\nsection\n", 0, start) + 1
    right = text.index("end " + namespace + "\nend\n", start) + len("end " + namespace + "\nend\n")
    return left, right

end = span(donor, f"H2CatI{index}")[1]
source = donor[:end]
source = "import Mathlib\n" + source[source.index("\nsection\n"):]
for namespace, suffix in [(f"H2EI{index}", "cursor"), (f"H2CatI{index}", "conclusion")]:
    l, r = span(source, namespace)
    source = source[:l] + (root / f"h{lane}-catI-{suffix}.lean").read_text() + source[r:]
# Earlier H2Mid1 finite residue checks do not occur in the Cat I dependency closure.
source = re.sub(r"(?ms)^namespace H2Mid[12]\n.*?^end H2Mid[12]\n","",source)
source += f"\n#print axioms H2CatI{index}.catI_exact\n"
output_path.write_text(source)
