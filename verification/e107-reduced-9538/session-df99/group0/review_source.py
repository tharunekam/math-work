#!/usr/bin/env python3
"""Independent exact-byte/literal-contract review; performs no Lean acceptance."""
import datetime
import hashlib
import json
import pathlib
import re
import subprocess

ROOT = pathlib.Path('/workspace/scratch/81a636f26174/e107')
OUT = pathlib.Path('/workspace/scratch/81a636f26174/audit/e107-group0-source-review-df99.json')
PIN = '2f16ff57179cc4f3942875baa7c34ff22c31b334'
PREFIX = 'verification/e107-reduced-9538/session-82f0/canonical-packet/group0/'
ORIGINAL_PATH = PREFIX + 'preflight/originals/reduction01.lean'
INTERMEDIATE = 'lemmas/E107SessionDf99/PacketGroups/Group0/Intermediate.lean'
CLOSURE = 'lemmas/E107SessionDf99/PacketGroups/Group0/Validation/CloseGroup.lean'
Q = 'OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H1_R2'
R = Q + '_H1_R1'
EXPECTED_ORIGINAL_SHA = '6f6513fa47db7a4a78effb3e9b3ebdd33f3a9d3ef7484fcbed63e7768a1f007d'
EXPECTED_FROZEN = {
 'lemmas/E107Session82f0/PacketGroups/Group0/Leaf00.lean': '4be95a402f609332b716ae9db3b1d79d12c0dc293e9f4bc9eb375913a5915d34',
 'lemmas/E107Session82f0/PacketGroups/Group0/Leaf01.lean': '210a08c0e2899442af22f0a9263777afc3b4c557eeae16af1c187e081a0ace23',
 'lemmas/E107Session82f0/PacketGroups/Group0/Leaf02.lean': '8a085080fa941c7a2fcdd683e6d41b558603d8e5004c2b5576cd1677f65cb85a',
 'lemmas/E107Session82f0/PacketGroups/Group0/Validation/Leaf00.lean': 'bb1d59a6208480d67db4571f446d6e21b4be623a81fb138dd63cd917456c1600',
 'lemmas/E107Session82f0/PacketGroups/Group0/Validation/Leaf01.lean': 'db8d34dadd5c9e8ba2c5ad13edba52094e5f4f33eb47af181c4e3bae58d7733f',
 'lemmas/E107Session82f0/PacketGroups/Group0/Validation/Leaf02.lean': '986c8672be84ea5faf7b9d2fb06218f92173a83768a7c337271991e4414d008d',
 'lemmas/E107Session82f0/Prototype/Root.lean': 'e75848b7f627a9191da6bddb32df06ed577527ff3f27bee609d4b94183befb08',
 'lemmas/E107Session82f0/PacketSmoke/Case255/Quadrant.lean': '4c340ec18eed26433b2c1cfd0bc637bac828cf9c5afe58f1b67f888e01236f47',
}

def binding(data):
 return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
         'git_blob': hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()}

def git_bytes(path):
 return subprocess.check_output(['git','show',PIN+':'+path],cwd=ROOT,timeout=60)

def strip_comments(s):
 out=[]; i=0; depth=0
 while i < len(s):
  if s.startswith('/-',i): depth+=1; i+=2; continue
  if depth:
   if s.startswith('-/',i): depth-=1; i+=2
   else: i+=1
   continue
  if s.startswith('--',i):
   end=s.find('\n',i); i=len(s) if end<0 else end; continue
  out.append(s[i]); i+=1
 if depth: raise ValueError('unterminated block comment')
 return ''.join(out)

def compact(s): return re.sub(r'\s+',' ',s).strip()

def main():
 checks=[]
 def check(name,passed,detail=None):
  checks.append({'check':name,'pass':bool(passed),'detail':detail})
 for path in [INTERMEDIATE,CLOSURE]:
  if not (ROOT/path).exists(): raise SystemExit('Source not yet present: '+path)
 original=git_bytes(ORIGINAL_PATH)
 actual=(ROOT/INTERMEDIATE).read_bytes()
 close=(ROOT/CLOSURE).read_bytes()
 check('original source exact historical hash',hashlib.sha256(original).hexdigest()==EXPECTED_ORIGINAL_SHA)
 check('original source length',len(original)==98869)
 marker=b'\n/-\nCanonical certificate packaging'
 check('unique exact documentation opener',original.count(marker)==1)
 expected=original.replace(marker,b'\n/-!\nCanonical certificate packaging',1)
 check('reducer is exact one-byte module-doc repair',actual==expected)
 check('reducer has exactly one extra byte',len(actual)==len(original)+1)
 code=strip_comments(actual.decode())
 check('literal reducer imports',re.findall(r'^import (.+)$',code,re.M)==['OMAReductions.'+Q.removeprefix('OMA.')])
 check('literal namespace',re.findall(r'^namespace (.+)$',code,re.M)==[R])
 expected_premises=[f'def H1 : Prop := ∀ i : Nat, 0 ≤ i → i < 101 → RawRefuted i',
                    f'def H2 : Prop := ∀ i : Nat, 101 ≤ i → i < 133 → RawRefuted i',
                    f'def H3 : Prop := ∀ i : Nat, 133 ≤ i → i < 163 → RawRefuted i']
 check('all three literal original premises',all(x in code for x in expected_premises))
 expected_main=f'theorem main : H1 → H2 → H3 → {Q}.H1 := by\n  intro h1 h2 h3 i hlo hhi\n  change RawRefuted i\n  by_cases bound1 : i < 101\n  · exact h1 i (by omega) bound1\n  by_cases bound2 : i < 133\n  · exact h2 i (by omega) bound2\n  exact h3 i (by omega) hhi'
 check('literal original reducer main and exhaustive split',expected_main in code)
 frozen=[]
 for path,sha in EXPECTED_FROZEN.items():
  b=git_bytes(path)
  row={'path':path,**binding(b)}
  check('frozen prerequisite hash '+path,hashlib.sha256(b).hexdigest()==sha)
  if (ROOT/path).exists():
   row['working_copy_unchanged']=(ROOT/path).read_bytes()==b
   check('working frozen prerequisite unchanged '+path,row['working_copy_unchanged'])
  frozen.append(row)
  if '/Validation/Leaf' in path:
   number=path.split('Leaf')[-1].removesuffix('.lean'); k=int(number)+1
   clean=strip_comments(b.decode())
   check('frozen leaf namespace and exact type '+number,
         f'namespace E107Group0Leaf{number}_82f0' in clean and
         f'theorem OMA.solution : {R}.H{k} := by' in clean)
 ccode=strip_comments(close.decode())
 ns=re.findall(r'^namespace (.+)$',ccode,re.M)
 check('one session-owned closure namespace',len(ns)==1 and 'df99' in ns[0].lower())
 check('literal closure imports',re.findall(r'^import (.+)$',ccode,re.M)==
       [f'E107Group0ValidationLeaf0{i}_82f0' for i in range(3)])
 expected_terms='\n'.join([f'    E107Group0Leaf0{i}_82f0.OMA.solution' for i in range(3)])
 expected_closure=f'theorem closed : {Q}.H1 :=\n  {R}.main\n'+expected_terms
 check('exact unconditional literal closure',compact(expected_closure) in compact(ccode))
 if len(ns)==1:
  expected_program='\n'.join([*(f'import E107Group0ValidationLeaf0{i}_82f0' for i in range(3)),
                              'set_option autoImplicit false',
                              'set_option relaxedAutoImplicit false',
                              f'namespace {ns[0]}',expected_closure,f'end {ns[0]}'])
  check('no other closure declarations or commands',compact(ccode)==compact(expected_program))
 for name,body in [(INTERMEDIATE,code),(CLOSURE,ccode)]:
  banned=re.findall(r'\b(?:sorry|admit|axiom|unsafe|native_decide|run_elab)\b|#(?:eval|reduce|print|check)|skipKernelTC',body)
  check('no disallowed tokens '+name,not banned,banned)
 check('all original credits preserved in reducer',all(x in actual.decode() for x in
       ['sess-20261211-2248-l8f5','W9061580/W9061629','b95b, 92ea, a639','3823 supplied the semantic bridge; 7759']))
 report={'schema':'e107-group0-df99-independent-source-review-v1',
         'session_id':'sess-20261214-0410-df99','reviewer_role':'independent child pr_audit',
         'observed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
         'claim_commit':PIN,'original':{'path':ORIGINAL_PATH,**binding(original)},
         'sources':[{'path':INTERMEDIATE,**binding(actual)},{'path':CLOSURE,**binding(close)}],
         'frozen_prerequisites':frozen,'checks':checks,
         'status':'PASS_SOURCE_REVIEW' if all(x['pass'] for x in checks) else 'FAIL_SOURCE_REVIEW',
         'lean_compilation_performed_by_this_review':False,'kernel_replay_performed_by_this_review':False,
         'stock_acceptance_claimed':False,'group0_proved_claimed':False,'registered_root_proved_claimed':False,
         'limits':['Static source/provenance review only. The actual Lean compiler and independent kernel replay remain required.',
                   'Validation imports are staged module aliases; execution must bind them to the exact frozen sources.',
                   'The exact target is only original cases 0 through 162. No quadrant or full990 conclusion is asserted.']}
 OUT.write_text(json.dumps(report,indent=2)+'\n')
 print(json.dumps({'output':str(OUT),'status':report['status'],'checks':len(checks),
                   'failures':[x for x in checks if not x['pass']]},indent=2))
 raise SystemExit(0 if report['status']=='PASS_SOURCE_REVIEW' else 1)

if __name__=='__main__': main()
