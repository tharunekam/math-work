"""Flatten a local theorem closure for size/collision analysis and staged rechecks.

This only writes a private development candidate. The registered theorem, mandatory
first import, and a completed proof belong to the eventual official integration.
"""
import argparse, collections, hashlib, json,re
from pathlib import Path
dev=Path(__file__).resolve().parent; own=dev.parent; base=own.parent
dirs=[own,base/'uniform',base/'contraction-lean',base/'root-lean',base/'scalar-lean']
p=argparse.ArgumentParser();p.add_argument('targets',nargs='+');p.add_argument('--out',type=Path,required=True)
p.add_argument('--serial-reflection',action='store_true',help='elaborate concrete numeric certificate declarations sequentially');
p.add_argument('--controlled-substitution',action='store_true',help='use the full-Mathlib checked H2 substitution proof revision');
p.add_argument('--mathlib-comparison-spacing',action='store_true',help='separate comparisons from identifiers under the registered import syntax table');
p.add_argument('--registered-target',action='store_true',help='append the registered target to the complete source for exact whole-file checking');
p.add_argument('--compact-choose',action='store_true');p.add_argument('--active-records',action='store_true');
p.add_argument('--packed',action='store_true');p.add_argument('--quiet',action='store_true')
args=p.parse_args()
mods={}
for d in dirs:
 for f in d.glob('*.lean'):
  if f.stem in mods and f!=mods[f.stem]:
   if f.read_bytes()==mods[f.stem].read_bytes():continue
   raise ValueError(f'conflicting module {f.stem}')
  mods[f.stem]=f
if args.controlled_substitution:
 old=(dev/'H2SubstV2.txt').read_text();new=(dev/'H2SubstV3.txt').read_text()
 src=mods['H2Assembly'].read_text()
 assert src.count(old)==1
 dest=dev/'ControlledH2Assembly.lean'
 dest.write_text(src.replace(old,new))
 mods['H2Assembly']=dest
if args.compact_choose:
 dest=dev/'CompactCertifiedChoose.lean'
 orig=mods['CompactChoose'].read_text()
 dest.write_text(orig.replace('MO121687.CompactChoose','MO121687.CertifiedChoose'))
 mods['CertifiedChoose']=dest
if args.active_records:mods['FiniteGridRecords']=dev/'ActiveRecordsCandidate.lean'
elif args.packed:mods['FiniteGridRecords']=dev/'PackedRecordsCandidate.lean'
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
if args.mathlib_comparison_spacing:
 from lean_spacing import normalize
 parts=[normalize(x)[0] for x in parts]
serial_manifest=[]
if args.serial_reflection:
 from serial_leaves import serialize_piece
 for i,m in enumerate(order):
  parts[i],rows=serialize_piece(m,parts[i]);serial_manifest.extend(rows)
text='\n'.join('import '+m for m in sorted(external))+'\n'+''.join(parts)
if args.registered_target:
 if args.targets!=['RootComplete']:
  raise ValueError('registered output requires the complete exact local theorem')
 credit = '''/-!
# The multivariate coefficient inequality of Ewan Delanoy

Formal solution by @tharunekam. The subset expansion and direct dimension-three
proof adapt the reduction by @UlteriorAI at commit
047ae02d967a8e36b5385842d2f449944b844507. The two exponent levels were also
described in the desk contribution by @MMexicann. The arguments below establish
the rectangular rounding inequality, the top-group comparisons, and each finite
arithmetic certificate used by the final theorem.
-/
'''
 text='import OMAStatements.S_mo_121687\n'+text.replace('\n\nsection\n','\n\n'+credit+'\nsection\n',1)
 text+='\ntheorem OMA.solution : type_of% @OMA.S_mo_121687.main :=\n  MO121687.Full.coefficient_inequality\n'
if not args.out.resolve().is_relative_to(own):raise ValueError('development output outside owned directory')
if args.registered_target and args.out.exists() and args.out.read_text()!=text:
 raise RuntimeError('frozen release path has different content; select a new revision directory')
args.out.write_text(text)
receipt={'targets':args.targets,'bytes':len(text.encode()),'sha256':hashlib.sha256(text.encode()).hexdigest(),
         'files':{m:hashlib.sha256(mods[m].read_bytes()).hexdigest() for m in order},'packed_records':args.packed or args.active_records,'active_only':args.active_records,'compact_choose':args.compact_choose,'mathlib_comparison_spacing':args.mathlib_comparison_spacing,'controlled_substitution':args.controlled_substitution,'serial_reflection':args.serial_reflection,
         'status':'private flattened research candidate; no compiler receipt implied'}
args.out.with_suffix('.closure.json').write_text(json.dumps(receipt,indent=2)+'\n')
if args.serial_reflection:
 args.out.with_suffix('.numeric-definitions.json').write_text(json.dumps(serial_manifest,indent=2)+'\n')
if not args.quiet:print(len(order),'modules;',len(text.encode()),'bytes;',receipt['sha256'])
