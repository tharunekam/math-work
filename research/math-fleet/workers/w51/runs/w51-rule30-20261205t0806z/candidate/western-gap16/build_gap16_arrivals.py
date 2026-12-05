"""Emit bounded Lean evaluations for the 38 windows of the sharp onset."""
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path

base = Path(__file__).resolve().parent
out = base / 'arrival'
out.mkdir(exist_ok=True)
cover = json.loads((base / 'gap16-prefix-cover.json').read_bytes())['windows']
depth = 87867
onset = 29466
p = 16
witness = 87843
mask = (1 << (depth + 1)) - 1
chain_ends = {i * 2048: (f'state{i}', f'end{i}') for i in range(0, 55, 6)}
chain_ends[117324] = ('state58', 'end58')
targets = {window['reference_time'] for window in cover} | {onset - 1 + witness}
refs = dict(chain_ends)
anchors = {}
for target in sorted(targets):
    prior = max(time for time in refs if time <= target)
    while target - prior > 1024:
        checkpoint = min(target, prior + 2048)
        anchors[checkpoint] = prior
        refs[checkpoint] = (f'row{checkpoint}', f'at{checkpoint}')
        prior = checkpoint
values = {}
row = 1
for time in range(max(targets) + 1):
    if time in anchors:
        values[time] = row
    row = ((row << 2) ^ ((row << 1) | row)) & mask
namespace = 'W51.Gap16Packed.ArrivalCertificate'
header = f'namespace {namespace}\nopen W51.Gap16Packed.Chain W51.Gap16Packed.Arrival\n'
settings = 'set_option maxRecDepth 64000 in\nset_option maxHeartbeats 40000000 in\n'
manifest = {}
def save(module, source):
    raw = (source.rstrip() + '\n').encode()
    (out / (module + '.lean')).write_bytes(raw)
    manifest[module] = {'sha256': sha256(raw).hexdigest(), 'bytes': len(raw)}
prev = 'Rule30Gap16ArrivalBase'
save(prev,'import Rule30Gap16Arrival\nimport Rule30Gap16Singleton\n\n' + header + """
theorem advanceFrom (t n x : Nat) (h : ticks cap t 1=x) :
    packed 87867 (t+n)=ticks cap n x :=
  (append_ticks cap t n 1).trans (congrArg (ticks cap n) h)

theorem transport (check : Nat → Bool) (t x : Nat)
    (h : packed 87867 t=x) (ok : check x=true) : check (packed 87867 t)=true :=
  (congrArg check h).trans ok
""" + f'\nend {namespace}\n')
for group, first in enumerate(range(0, len(anchors), 4), 1):
    base_name = f'Rule30Gap16ArrivalAnchors{group:02d}'
    group_times = list(anchors)[first:first+4]
    batches = [group_times] if group <= 2 else [[t] for t in group_times]
    for i, batch in enumerate(batches):
        module = base_name if i+1 == len(batches) else base_name + chr(65+i)
        lines = [f'import {prev}', header]
        for time in batch:
            t = anchors[time]
            ref, proof = refs[t]
            lines += [f'def row{time} : Nat := {hex(values[time])}',
                      settings + f'private theorem block{time} : ticks cap {time-t} {ref}=row{time} := by decide +kernel',
                      f'theorem at{time} : ticks cap {time} 1=row{time} :=',
                      f'  (advanceFrom {t} {time-t} {ref} {proof}).trans block{time}', '']
        lines += [f'#print axioms at{time}', f'end {namespace}']
        save(module, '\n'.join(lines))
        prev = module
checks = [(w['reference_time'], w['last_age'], 'lowMatch', 'match'+str(i))
          for i,w in enumerate(cover)]
checks.append((onset-1+witness,witness,'differs','predecessor'))
for group, first in enumerate(range(0,len(checks),6),1):
    module = f'Rule30Gap16ArrivalTests{group:02d}'
    lines = [f'import {prev}', header]
    for time, bit, kind, name in checks[first:first+6]:
        t = max(t for t in refs if t <= time)
        ref, proof = refs[t]
        fn = f'({kind} {depth} {p} {bit})'
        lines += [settings + f'private theorem check_{name} : {fn} (ticks cap {time-t} {ref})=true := by decide +kernel',
                  f'theorem {name} : {fn} (packed {depth} {time})=true :=',
                  f'  transport {fn} {time} (ticks cap {time-t} {ref})',
                  f'    (advanceFrom {t} {time-t} {ref} {proof}) check_{name}', '']
    lines += [f'#print axioms {name}', f'end {namespace}']
    save(module, '\n'.join(lines))
    prev = module
lines = [f'import {prev}', header,
         '/-- The full 87,867-observation prefix has settled by displacement 29,466. -/',
         'theorem prefix_onset : Prefix 29466 29482 87866 := by',
         '  intro r hr']
for i,w in enumerate(cover):
    lo,hi = w['first_age'],w['last_age']
    if i+1<len(cover):
        lines.extend([f'  by_cases bound{i} : r≤{hi}',f'  · exact segment {onset} {p} {depth} {lo} {hi} (by decide) match{i} r (by omega) bound{i}'])
    else:
        lines.append(f'  exact segment {onset} {p} {depth} {lo} {hi} (by decide) match{i} r (by omega) hr')
lines.extend(['', '/-- A mismatch one displacement earlier makes this onset minimal. -/',
    'theorem sharp_onset (d : Nat) : Prefix d (d+16) 87866 ↔ 29466≤d := by',
    '  constructor',
    '  · intro h',
    '    by_contra missing',
    '    have shifted := farther h (29465-d)',
    '    have base : d+(29465-d)=29465 := by omega',
    '    have near : d+16+(29465-d)=29481 := by omega',
    '    rw [base,near] at shifted',
    '    exact difference 29465 16 87867 87843 (by decide) predecessor (shifted 87843 (by decide))',
    '  · intro late',
    '    have shifted := farther prefix_onset (d-29466)',
    '    simpa only [show 29466+(d-29466)=d by omega,show 29482+(d-29466)=d+16 by omega] using shifted',
    '', '#print axioms prefix_onset', '#print axioms sharp_onset', f'end {namespace}'])
save('Rule30Gap16SharpOnset','\n'.join(lines).replace('    by_contra missing', '    apply Classical.byContradiction\n    intro missing'))
(out/'manifest.json').write_text(json.dumps({'source':'gap16-prefix-cover.json','anchors':len(anchors),'windows':len(cover),'sources':manifest},indent=2) + '\n')
print(len(anchors),len(cover),len(manifest),sum(v['bytes'] for v in manifest.values()))
