"""Rebuild and authenticate the registered Vega column embedding and coloring."""
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

UPSTREAM_SHA = 'e49b333098e13e030562f10232bcdb2367e9a9f8'
UPSTREAM_BLOB = 'c5c9fd124572d254e51a44405c02ad61b0c47f03'
UPSTREAM_PATH = 'reductions/Erdos128.erdos_128.R2.H2.R2.H2.R1.lean'
THEOREMS = ['core_row_rule', 'embed_injective', 'induced_columns',
            'registered_induced', 'embed_column', 'embed_exterior',
            'proper_after_third_row_deletion', 'deletedAt_removed',
            'deletedAt_injective', 'deleted_exactly']
ALLOWED = {'propext', 'Quot.sound', 'Classical.choice'}


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', default='lean')
    parser.add_argument('--upstream', required=True, type=Path,
                        help='Pinned upstream source file containing vega_adj_symm')
    parser.add_argument('--work-dir', required=True, type=Path)
    args = parser.parse_args()
    work = args.work_dir.resolve()
    work.mkdir(parents=True, exist_ok=True)
    source = Path(__file__).with_name('ColumnEmbeddings.lean').read_bytes()
    upstream = args.upstream.read_bytes()
    git_blob = hashlib.sha1(b'blob ' + str(len(upstream)).encode() + b'\0' + upstream).hexdigest()
    assert git_blob == UPSTREAM_BLOB
    predicate = source.split(b'def registeredAdj ', 1)[1].split(b'  match x, y with\n', 1)[1].split(b'\n\ntheorem', 1)[0]
    prefix = upstream.split(b'lemma vega_adj_symm ', 1)[1].split(b'    (h : match x, y with\n', 1)[1]
    assert prefix.startswith(predicate + b') :\n    match y, x with')
    assert re.findall(rb'^import (\S+)$', source, re.MULTILINE) == [b'Init']
    assert not re.search(rb'\b(?:sorry|admit|axiom|native_decide)\b', source)
    tmp_source = work / 'ColumnEmbeddings.lean'
    tmp_source.write_bytes(source)
    obj = work / 'ColumnEmbeddings.olean'
    obj.unlink(missing_ok=True)
    version = subprocess.check_output([args.lean, '--version'], text=True).strip()
    flags = ['-j1', '-DautoImplicit=false', '-o', obj.name, tmp_source.name]
    run = subprocess.run([args.lean, *flags], cwd=work, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, check=False)
    raw = run.stdout
    (work / 'native-column-output.txt').write_bytes(raw)
    if run.returncode:
        raise SystemExit(raw.decode(errors='replace'))
    assert obj.is_file() and obj.stat().st_size > 0
    output = ' '.join(raw.decode().split())
    ax = {}
    for name in THEOREMS:
        symbol = "'VegaColumns."+name+"'"
        m = re.search(re.escape(symbol) + r' depends on axioms:\s*\[([^\]]*)\]', output)
        if m:
            ax[name] = [t.strip() for t in m.group(1).split(',') if t.strip()]
        else:
            assert symbol + ' does not depend on any axioms' in output, (name, output)
            ax[name] = []
        assert set(ax[name]) <= ALLOWED
    red = {'repository':'lefttosolve2/open-math-agents','commit':UPSTREAM_SHA,'path':UPSTREAM_PATH,
           'blob':git_blob,'source_sha256':sha256(upstream),'lemma':'vega_adj_symm',
           'ordered_match_arms_byte_count':len(predicate),'ordered_match_arms_sha256':sha256(predicate)}
    result = {'source':'ColumnEmbeddings.lean','source_sha256':sha256(source),
              'source_bytes':len(source),'registered_edge_hypothesis':red,
              'compiler':version,'flags':flags,'exit_code':run.returncode,'imports':['Init'],
              'object_sha256':sha256(obj.read_bytes()),'object_bytes':obj.stat().st_size,
              'stdout_sha256':sha256(raw),'theorem_axioms':ax}
    (work / 'native-column-embedding.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
