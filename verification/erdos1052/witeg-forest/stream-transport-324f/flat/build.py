"""Assemble the string-free insertion and test its exact position in both source layouts."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
TRANSPORT = HERE.parent
ROOT = TRANSPORT.parent
CHECKOUT = ROOT / 'upstream'
TARGET = json.loads((ROOT / 'numeric/lint.json').read_text())['file']
END = b'end WitegNumericInstructions\nend\n'
AUDITS = b''.join(
    f'#print axioms StreamRelabel324f.{name}\n'.encode()
    for name in ['broaden_run', 'packed_of_accepted', 'verify_of_accepted']
)
LIMIT = 524288


def digest(data):
    return hashlib.sha256(data).hexdigest()


def offset(data):
    pos = data.index(END) + len(END)
    assert data[pos:].startswith(b'\nsection\nnamespace WitegNumericInstructions\n')
    return pos


def main():
    used = {}
    pieces = []
    for label, name in [('law', 'WitegDecodedTransport'), ('law', 'WitegPruneTransport'),
                        ('relabel', 'StreamRelabel324f'), ('relabel', 'StreamRun324f'),
                        ('relabel', 'StreamWidening324f')]:
        path = TRANSPORT / label / (name + '.lean')
        source = path.read_bytes()
        used[name] = digest(source)
        text = source.decode()
        if name == 'WitegDecodedTransport':
            # The widening proof only uses these two evaluator definitions.
            text = ('namespace WitegDecodedTransport\nopen WitegForest\n\n'
                    + text[text.index('def runDecoded '):text.index('theorem test_eq ')]
                    + text[text.index('def verifyWith '):text.index('def Matching ')]
                    + 'end WitegDecodedTransport\n')
        text = re.sub(r'^import .*\n|^#print axioms .*\n', '', text, flags=re.MULTILINE)
        text = re.sub(r'/-!.*?-/', '', text, flags=re.DOTALL).strip()
        pieces.append(text)
    fragment = ('\nsection\n' + '\n\n'.join(pieces) + '\nend\n').encode()
    assert not re.search(rb'\b(sorry|axiom|unsafe|String)\b|^import |^#', fragment, re.M)
    (HERE / 'InsertWidening.lean').write_bytes(fragment)

    original = (ROOT / 'numeric/original.lean').read_bytes()
    pure = (ROOT / 'numeric/rows/PureNumericDefault.lean').read_bytes()
    native_prefix = pure[:offset(pure)]
    original_prefix = original[:offset(original)]
    body = b'\nsection\nnamespace WitegFiniteAbundance\n'
    assert native_prefix[native_prefix.index(body):] == original_prefix[original_prefix.index(body):]
    (HERE / 'RegisteredCoreWithWidening.lean').write_bytes(native_prefix + fragment + b'\n' + AUDITS)
    (HERE / 'ImportsWithWidening.lean').write_bytes(b'import PureNumericDefault\n' + fragment + b'\n' + AUDITS)

    layouts = {}
    for variant in ['original', 'repaired']:
        src = (ROOT / 'numeric' / (variant + '.lean')).read_bytes()
        cut = offset(src)
        combined = src[:cut] + fragment + src[cut:]
        base = HERE / variant
        target = base / TARGET
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(combined)
        reductions = base / 'reductions'
        if not reductions.exists():
            reductions.symlink_to(CHECKOUT / 'reductions', target_is_directory=True)
        cmd = [sys.executable, '-I', str(CHECKOUT / 'tools/lint.py'), TARGET,
               str(CHECKOUT / 'data/catalog.json')]
        lint = subprocess.run(cmd, cwd=base, capture_output=True, text=True, check=True)
        result = json.loads(lint.stdout)
        assert result['ok'] is True and result['theorem'] == 'OMA.solution'
        (base / 'lint.json').write_text(json.dumps(result, indent=2) + '\n')
        assert src == combined[:cut] + combined[cut+len(fragment):] and len(combined) <= LIMIT
        layouts[variant] = dict(source_sha256=digest(src), original_bytes=len(src), offset=cut,
                                combined_sha256=digest(combined), bytes=len(combined),
                                remaining_bytes=LIMIT-len(combined), lint_exit=lint.returncode)
    manifest = dict(modules=used, fragment_sha256=digest(fragment), fragment_bytes=len(fragment),
                    max_bytes=LIMIT, shared_native_prefix_sha256=digest(native_prefix),
                    stock_linter_sha256=digest((CHECKOUT / 'tools/lint.py').read_bytes()), layouts=layouts)
    (HERE / 'assembly.json').write_text(json.dumps(manifest, indent=2) + '\n')
    print(json.dumps(layouts))


if __name__ == '__main__':
    main()
