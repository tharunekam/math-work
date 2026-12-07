"""Build the model-to-irreducibility proof bindings from the exact original declarations."""
import json
import re
from pathlib import Path

root = Path(__file__).resolve().parent
finite = root.parent.parent/'finite'
charts = json.loads((root/'four-coefficient-spokes.json').read_text())
moduli = {}
pattern = r'^theorem irreducible(\d+) : Irreducible \(modulusPoly \(\.(linear|quadratic|cubic|quartic) (.+?)\)\) := by$'
for number, kind, literal in re.findall(pattern,(finite/'NormalizedFieldList.lean').read_text(),re.M):
    coefficients = tuple(map(int,re.findall(r'-?\d+',literal)))
    assert len(coefficients)==['linear','quadratic','cubic','quartic'].index(kind)+1 and coefficients not in moduli
    moduli[coefficients] = number
assert len(charts)==159 and len(moduli)==35
assert set(moduli)=={tuple(c['modulus']) for c in charts}
dest = root/'registered'
dest.mkdir(exist_ok=True)
for start in range(0,len(charts),8):
    page = '%02d' % (start//8)
    text = 'import FieldRegisteredData\nimport FieldPairIndices\nimport FieldTableLink'+page+'\n\nnamespace Erdos132.FieldTables\nset_option maxRecDepth 90000\n'
    for c in charts[start:start+8]:
        key = '%d_%d' % (c['id'],c['index'])
        field = 'Erdos132.FieldSpoke.Data.r'+key
        quota = 'Erdos132.FieldQuota.root'+key
        special = 'some (2,3)' if key=='5434_0' else 'none'
        irred = moduli[tuple(c['modulus'])]
        text += f'theorem model_{key} : Registered {field} {quota} :=\n'
        text += f'  ⟨{field}_covered, {quota}_checked, linked_{key},\n'
        text += f'   Erdos132.FourCoefficient.Normalized.irreducible{irred}, by decide +kernel,\n'
        text += f'   {special}, anchors_{key}, binding_{key}⟩\n#print axioms model_{key}\n'
        text += f'theorem indexing_{key} : Erdos132.FieldQuota.PairIndices.paletteOK {field}=true := by decide +kernel\n#print axioms indexing_{key}\n'
    (dest/('FieldRegisteredPage'+page+'.lean')).write_text(text+'end Erdos132.FieldTables\n')
print('159 proofs bound to 35 normalized irreducible polynomials in 20 independent pages.')
