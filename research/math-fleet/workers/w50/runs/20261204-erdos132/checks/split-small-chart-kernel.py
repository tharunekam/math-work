"""Split the exact 133 finite chart checks into separately compiled Lean modules."""
import argparse
from pathlib import Path
import re


def split(source: Path, output: Path) -> list[str]:
    original = source.read_text()
    definitions, first, rest = original.partition('def batch00')
    batches, final, conclusion = (first + rest).partition('def charts')
    if not first or not final or definitions.count('private def checkChart') != 1:
        raise ValueError('unrecognized finite chart source')
    namespace = 'Erdos132.FiveAdicSmallCharts'
    starts = list(re.finditer(r'^def batch(\d+) : List Chart :=', batches, re.MULTILINE))
    if [m[1] for m in starts] != [f'{i:02}' for i in range(23)]:
        raise ValueError('the 23 ordered chart batches are required')
    modules = {'FiveSmallData': definitions.replace('private def checkChart', 'def checkChart') + '\nend ' + namespace + '\n'}
    page_names = []
    for i, match in enumerate(starts):
        chunk = batches[match.start():starts[i + 1].start() if i + 1 < len(starts) else len(batches)]
        declaration = f'private theorem batch{match[1]}_ok'
        if chunk.count(declaration) != 1 or chunk.count('private theorem') != 1:
            raise ValueError('missing or unexpected chart proof in batch ' + match[1])
        name = 'FiveSmallPage' + match[1]
        page_names.append(name)
        header = f'import FiveSmallData\n\nnamespace {namespace}\nset_option maxRecDepth 200000\nset_option maxHeartbeats 0\n\n'
        modules[name] = header + chunk.replace('private theorem', 'theorem') + '\nend ' + namespace + '\n'
    imports = '\n'.join('import ' + name for name in page_names)
    modules['FiveAdicSmallCharts'] = imports + f'\n\nnamespace {namespace}\nset_option maxRecDepth 200000\nset_option maxHeartbeats 0\n\n' + final + conclusion
    output.mkdir(parents=True, exist_ok=True)
    for name, contents in modules.items():
        (output / (name + '.lean')).write_text(contents)
    return list(modules)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('output', type=Path)
    options = parser.parse_args()
    print('\n'.join(split(options.source, options.output)))
