from pathlib import Path

ROOT = Path(__file__).resolve().parent
statement = ROOT / 'mo-20135-statement.lean'
component_names = [
    'MO20135Density.lean',
    'MO20135Asymptotics.lean',
    'MO20135Cutoff.lean',
    'MO20135Graphs.lean',
    'MO20135Conclusion.lean',
]

def split_imports(source):
    imports, body = [], []
    for line in source.splitlines():
        (imports if line.startswith('import ') else body).append(line)
    return imports, '\n'.join(body) + '\n'

imports, bodies = [], []
for name in component_names:
    imp, body = split_imports((ROOT / name).read_text())
    imports.extend(imp)
    bodies.append('-- Component: ' + name + '\n' + body)
imports = list(dict.fromkeys(imports))
proof = '\n'.join(['import OMAStatements.S_mo_20135'] + imports) + '\n\n' + '\n'.join(bodies)
(ROOT / 'mo-20135-proof.lean').write_text(proof)
statement_imports, statement_body = split_imports(statement.read_text())
prototype = '\n'.join(dict.fromkeys(statement_imports + imports)) + '\n\n' + statement_body + '\n' + '\n'.join(bodies)
prototype += '\nexample : type_of% @_root_.OMA.S_mo_20135.main := @_root_.OMA.solution\n'
prototype += '#print axioms OMA.solution\n'
(ROOT / 'MO20135Combined.lean').write_text(prototype)
print('Prepared standalone prototype and proof-only submission source.')
