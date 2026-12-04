import ast
import re
from pathlib import Path


def gp_array(path, name):
    line = next(line for line in Path(path).read_text().splitlines() if line.startswith(name + "="))
    return ast.literal_eval(line[len(name) + 1 :].removesuffix(";"))


program = Path("primitive/discriminant_one.m").read_text()
entries = re.findall(r"\(K!(\[[0-9,\s-]+\])\)/([0-9]+)", program)
entries = [[int(denominator)] + ast.literal_eval(numerator) for numerator, denominator in entries]

change, form = gp_array("primitive/data.gp", "primitiveData")
coefficient_a = gp_array("../second_data.gp", "c308Input")[0]
target = gp_array("legendre_data.gp", "class308Legendre")[0]
assert entries == [coefficient_a, target, *change, *form]
print("Standalone input matches all 17 exact native-field coefficients.")
