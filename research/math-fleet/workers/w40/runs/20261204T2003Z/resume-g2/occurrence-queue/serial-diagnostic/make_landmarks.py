"""Generate an instrumented diagnostic from the unchanged occurrence-queue submission."""
from hashlib import sha256
import json
import lzma
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / 'serial-variant'
REQ = json.loads((SOURCE/'official-request.json').read_bytes())
HELPER = '''private def w40DiagnosticMark (line : Nat) : IO Unit := do
  IO.FS.withFile "W40-landmarks.tsv" .append fun handle => do
    let now ← IO.monoMsNow
    handle.putStrLn (toString line ++ "\\t" ++ toString now)
    handle.flush
'''


def create(directory):
    original = lzma.decompress((SOURCE/REQ['submission_xz']).read_bytes())
    if len(original) != 522933 or sha256(original).hexdigest() != '7e6e40f853c92e50fde340e5b1b89481c230213fb9398ea1b3d9142f278b0c6b':
        raise ValueError('Unexpected original source')
    lines = original.decode().splitlines(keepends=True)
    additions = {}
    descriptions = {}
    def add(n, label, extra=''):
        additions[n] = extra + f'#eval w40DiagnosticMark {n}\n'
        descriptions[n] = label
    add(1,'canonical import read; diagnostic opened',HELPER)
    for i,s in enumerate(lines):
        n = i + 1
        if re.fullmatch(r'end [A-Za-z0-9_.]+\s*',s):
            add(n,s.strip())
        named = re.match(r'def (paths|[gf]\d+|pass\d+) : PLift .*:= ⟨by .*⟩\s*$',s)
        if named:
            add(n,named[1])
        if len(s) > 5000 and re.match(r'(?:private )?def \w+',s) and re.search(r'[\])}]\s*$',s) and i+1 < len(lines) and re.match(r'^(?:\s*$|(?:private )?(?:def|theorem|end|set_option|namespace)\b)',lines[i+1]):
            add(n,s.split(':=')[0].strip()[:100])
    add(len(lines),'original OMA.solution command read')
    text = ''.join(v + additions.get(n,'') for n,v in enumerate(lines,1))
    # Removing the known insertions reconstructs every original byte in order.
    offset=0
    original_parts=[]
    for n,v in enumerate(lines,1):
        original_parts.append(text[offset:offset+len(v)])
        offset+=len(v)
        marker=additions.get(n,'')
        assert text[offset:offset+len(marker)]==marker
        offset+=len(marker)
    assert offset==len(text) and ''.join(original_parts).encode()==original
    target = 'OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1'
    text += f'example : {target} := OMA.solution\n#print axioms OMA.solution\n#eval w40DiagnosticMark {len(lines)+1}\n'
    descriptions[len(lines)+1] = 'diagnostic exact-type guard and axiom report requested'
    output = text.encode()
    assert sum(name.startswith('pass') for name in descriptions.values())==80
    assert sum(bool(re.fullmatch(r'[fg]\d+',name)) for name in descriptions.values())==30
    directory.mkdir(parents=True,exist_ok=True)
    (directory/'W40Instrumented.lean').write_bytes(output)
    receipt={'original_sha256':sha256(original).hexdigest(),'original_bytes':len(original),
             'instrumented_sha256':sha256(output).hexdigest(),'instrumented_bytes':len(output),
             'landmarks_by_original_line':descriptions,
             'semantics':'Each line is written by an executed frontend command. Asynchronous theorem work may continue after that line.',
             'source':'../serial-variant/'+REQ['submission_xz'], 'official_verdict':False}
    (directory/'diagnostic-input.json').write_text(json.dumps(receipt,indent=2)+'\n')
    return receipt


if __name__=='__main__':
    r=create(Path(sys.argv[1]))
    print(r['instrumented_sha256'],r['instrumented_bytes'],len(r['landmarks_by_original_line']))
