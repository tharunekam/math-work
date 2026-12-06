"""Split each numeric module into independently checked rows, preserving all theorem statements."""
from pathlib import Path
import re
import sys

source, target = map(Path, sys.argv[1:3])
target.mkdir(parents=True, exist_ok=True)
(target/'RectangleArithmetic.lean').write_bytes((source/'RectangleArithmetic.lean').read_bytes())
order = ['RectangleArithmetic']
for num in range(4):
    name = f'C{num}'
    text = (source/f'{name}.lean').read_text()
    body, cases = text.split('theorem finite_cover', 1)
    chunks = re.split(r'(?=private def row_\d+ : List Nat)', body)
    prefix = chunks.pop(0)
    module = prefix.split('def n : Nat', 1)[0]
    close = f'\nend SunA154258.HardRectangle.{name}\n'
    data_name = name + 'Data'
    (target/f'{data_name}.lean').write_text(prefix + close)
    order.append(data_name)
    imports = []
    for start in range(0,len(chunks),8):
        shard = f'{name}Rows{start}'
        part = ''.join(chunks[start:start+8]).replace('private theorem verified_', 'theorem verified_')
        part = module.replace('public import RectangleArithmetic', 'public import ' + data_name) + part + close
        (target/f'{shard}.lean').write_text(part)
        order.append(shard)
        imports.append('public import ' + shard)
    wrapper = module.replace('public import RectangleArithmetic','\n'.join(imports))
    (target/f'{name}.lean').write_text(wrapper + 'theorem finite_cover' + cases)
    order.append(name)
for name in ['RectangleProof', 'ExactRectangles']:
    (target/f'{name}.lean').write_bytes((source/f'{name}.lean').read_bytes())
    order.append(name)
(target/'order.txt').write_text('\n'.join(order) + '\n')
