"""Bind the existing 159 field model declarations to the actual quota declarations."""
import ast
import json
import hashlib
import re
from pathlib import Path

root = Path(__file__).resolve().parent
output = root / 'table-links'
output.mkdir(exist_ok=True)
charts = json.loads((root / 'four-coefficient-spokes.json').read_text())
source_blobs = {}
charged_rows = []

def record_source(path):
    raw = path.read_bytes()
    header = ('blob %d\0' % len(raw)).encode()
    source_blobs[str(path.relative_to(root))] = hashlib.sha1(header + raw).hexdigest()

record_source(root / 'four-coefficient-spokes.json')
fields = {}
quotas = {}

def declarations(folder, kind, target):
    for source in sorted((root / folder).glob('*.lean')):
        data = source.read_text()
        record_source(source)
        namespace = re.search(r'^namespace\s+(\S+)\s*$',data,re.M).group(1)
        for match in re.finditer(r'^def\s+(\w+)\s*:\s*'+kind+r'\s*:=\s*([^\n]+(?:\n  [^\n]+)*)',data,re.M):
            name, code = match.groups()
            key = re.search(r'(\d{4})_(\d+)$',name)
            assert key, (source.name,name)
            pair = tuple(map(int,key.groups()))
            assert pair not in target
            target[pair] = (source.stem,namespace+'.'+name,code)

declarations('spoke-lean','Model',fields)
declarations('quota-lean','Root',quotas)
expected = {(c['id'],c['index']) for c in charts}
assert set(fields)==set(quotas)==expected and len(expected)==159
refs = []
stats = dict(fields=0,groups=0,charged_groups=0,strict_pairs=0,charged_roots=0)
for c in charts:
    key = (c['id'],c['index'])
    fm, fieldname, field_literal = fields[key]
    qm, quotaname, literal = quotas[key]
    n, word, groups, palette, anchor = ast.literal_eval(literal.replace('⟨','(').replace('⟩',')'))
    pack = lambda s: sum(int(x)*8**i for i,x in enumerate(s))
    assert n==c['n'] and word==pack(c['word'])
    rep = re.search(r'\.(linear|quadratic|cubic|quartic)((?:\s+(?:\(-?\d+\)|-?\d+))+),', field_literal)
    assert rep and list(map(int, re.findall(r'-?\d+', rep[2]))) == c['modulus']
    fcode = (field_literal[:rep.start()] + '0,' + field_literal[rep.end():]).replace('⟨','(').replace('⟩',')')
    size, fword, _, fpalette, triples, fgroups = ast.literal_eval(fcode)
    padded = lambda v: tuple(v) + (0,)*(4-len(v))
    assert n == size and word == fword
    assert fpalette == list(map(padded,c['palette'])) and triples == list(map(tuple,c['old']))
    assert len(fgroups) == len(c['groups'])
    stats['fields'] += 1
    charged = False
    for gi, g in enumerate(c['groups']):
        fw, fn, fd = fgroups[gi]
        assert fw == list(map(pack,g['stars'])) and fn == padded(g['numerator']) and fd == padded(g['denominator'])
        stats['groups'] += 1
        words = {pack(w) for w in g['stars']}
        candidates = [h for h in groups if words <= set(h[0])]
        assert len(candidates)==1
        stars, forbidden = candidates[0]
        if not forbidden:
            continue
        assert len(palette)==5 and palette[4]==9
        assert all(v==[x]+[0]*(len(v)-1) for x,v in zip(palette,c['palette']))
        den = g['denominator']
        assert den[0] and not any(den[1:])
        assert g['numerator']==[9*x for x in den]
        a,b,d = anchor
        assert 0<=a<b<d<n
        for i,j in [(a,b),(a,d),(b,d)]:
            offset = i*(2*n-i-1)//2 + j-i-1
            index = (word//(8**offset))%8
            assert index<4 and c['palette'][index][0]==palette[index]
        charged_rows.append(dict(key='%d_%d'%key, group=gi, anchor=list(anchor), old_palette=palette[:4],
                                 new_numerator=fn[0], new_denominator=fd[0], long_pairs=len(forbidden)))
        stats['charged_groups'] += 1
        stats['strict_pairs'] += len(forbidden)
        charged = True
    stats['charged_roots'] += int(charged)
    refs.append((fm,fieldname,qm,quotaname,key))
assert stats['groups']==330 and stats['charged_roots']==20 and stats['strict_pairs']==30, stats
for page,offset in enumerate(range(0,len(refs),8)):
    batch = refs[offset:offset+8]
    modules = sorted({module for fm,_,qm,_,_ in batch for module in (fm,qm)})
    text = 'import FieldTables\nimport FieldSpokeAnchorCover\n' + ''.join('import %s\n'%module for module in modules)
    text += '\nnamespace Erdos132.FieldTables\nset_option maxRecDepth 90000\nset_option maxHeartbeats 5000000\n'
    for _,field,_,quota,key in batch:
        name = 'linked_%d_%d' % key
        text += 'theorem %s : agree %s %s=true := by decide +kernel\n' % (name,field,quota)
        text += '#print axioms %s\n' % name
        anchor = 'anchors_%d_%d' % key
        skip = '(some (2,3))' if key == (5434,0) else 'none'
        text += 'theorem %s : Erdos132.FieldSpoke.AnchorCover.check %s %s=true := by decide +kernel\n' % (anchor,field,skip)
        text += '#print axioms %s\n' % anchor
        bound = 'binding_%d_%d' % key
        text += 'theorem %s : Erdos132.FieldSpoke.AnchorCover.binding %s %s=true := by decide +kernel\n' % (bound,field,skip)
        text += '#print axioms %s\n' % bound
    text += 'end Erdos132.FieldTables\n'
    (output/('FieldTableLink%02d.lean'%page)).write_text(text)
receipt = json.loads((output/'original-declarations.json').read_text())
assert receipt['counts'] == stats and receipt['charged_groups'] == charged_rows
assert receipt['source_git_blobs'] == source_blobs
print(json.dumps(stats,sort_keys=True))
