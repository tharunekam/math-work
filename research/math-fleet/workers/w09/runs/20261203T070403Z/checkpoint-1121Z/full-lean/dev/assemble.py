"""Flatten a local theorem closure for size/collision analysis and staged rechecks.

This only writes a private development candidate. The registered theorem, mandatory
first import, and a completed proof belong to the eventual official integration.
"""
import argparse, collections, hashlib, json,re
from pathlib import Path
dev=Path(__file__).resolve().parent; own=dev.parent; base=own.parent
dirs=[own,base/'uniform',base/'contraction-lean',base/'root-lean',base/'scalar-lean']
p=argparse.ArgumentParser();p.add_argument('targets',nargs='+');p.add_argument('--out',type=Path,required=True)
p.add_argument('--packed',action='store_true');p.add_argument('--quiet',action='store_true')
args=p.parse_args()
mods={}
for d in dirs:
 for f in d.glob('*.lean'):
  if f.stem in mods and f!=mods[f.stem]:raise ValueError(f'duplicate module {f.stem}')
  mods[f.stem]=f
if args.packed:mods['FiniteGridRecords']=dev/'PackedRecordsCandidate.lean'
order=[];external=set()
def visit(name,stack=()):
 if name in order:return
 if name in stack:raise ValueError(f'cyclic modules {stack} {name}')
 for line in mods[name].read_text().splitlines():
  if not line.startswith('import '):continue
  im=line[7:].strip()
  if im in mods:visit(im,(*stack,name))
  elif im.startswith('Mathlib'):external.add(im)
  elif im!='Lean.Elab.Tactic.Omega':raise ValueError(f'unregistered import {im}')
 order.append(name)
for target in args.targets:visit(target)
# Module-private definitions in this closure have unique terminal names.
# Fail on newly introduced ambiguities, so their occurrences can be audited.
private=collections.defaultdict(list)
for m in order:
 s=mods[m].read_text()
 for key in re.findall(r'^private (?:noncomputable )?(?:theorem|lemma|def|abbrev) ([\w]+)',s,re.M):
  private[key].append(m)
clashes={k:v for k,v in private.items() if len(v)>1}
if clashes:raise ValueError(f'private declarations require disambiguation: {clashes}')
def one(name):
 s=mods[name].read_text()
 out=['','section','']; opts={}
 for line in s.splitlines():
  if line.startswith('import ') or line.startswith('#print axioms '):continue
  mo=re.fullmatch(r'set_option (maxRecDepth|maxHeartbeats|synthInstance.maxSize|synthInstance.maxHeartbeats) ([0-9]+)',line)
  if mo:
   opts[mo[1]]=mo[2];continue
  # These module options configure proof elaboration. Data literals do not
  # need the options, and existing per-declaration options are retained.
  if opts and re.match(r'^(?:private |protected )?(?:theorem|lemma|example)\b',line):
   out.extend('set_option '+key+' '+val+' in' for key,val in opts.items())
  out.append(line)
 return '\n'.join(out).rstrip()+'\n\nend\n'
parts=[one(m) for m in order]
text='\n'.join('import '+m for m in sorted(external))+'\n'+''.join(parts)
if not args.out.resolve().is_relative_to(own):raise ValueError('development output outside owned directory')
args.out.write_text(text)
receipt={'targets':args.targets,'bytes':len(text.encode()),'sha256':hashlib.sha256(text.encode()).hexdigest(),
         'files':{m:hashlib.sha256(mods[m].read_bytes()).hexdigest() for m in order},'packed_records':args.packed,
         'status':'private flattened research candidate; no compiler receipt implied'}
args.out.with_suffix('.closure.json').write_text(json.dumps(receipt,indent=2)+'\n')
if not args.quiet:print(len(order),'modules;',len(text.encode()),'bytes;',receipt['sha256'])
