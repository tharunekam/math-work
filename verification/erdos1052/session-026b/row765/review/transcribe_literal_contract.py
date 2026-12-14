from pathlib import Path
import hashlib,json,re,subprocess,os,datetime,collections
ROOT=Path('/workspace/scratch/448e01ac7b0a')
D=ROOT/'e1052-026b/review-765'
source=ROOT/'e1052-026b/row765/selection/CellOrdinary5749.lean'
raw=source.read_bytes();text=raw.decode();checks=[]
def need(ok,label):
 checks.append({'label':label,'passed':bool(ok)})
 if not ok: raise ValueError(label)
def identity(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
original={'commit':'61fa3e91347285df3e135ed9ecc204f34b9a0f56','path':'lemmas/E1052H3Ced9/remaining/CellOrdinary5749.lean','bytes':1391,'sha256':'e389fc5d6332168fc68ea09f454d39533ba838ff2396f47d076d7e2b119a96c1','git_blob':'c4693d694827d92c8f1104c60363ea7e230ed233'}
for k,v in identity(raw).items():need(v==original[k],'original exact '+k)
argv=['git','--no-replace-objects','-C',str(ROOT/'math-work'),'ls-tree','-z',original['commit'],'--',original['path']]
p=subprocess.run(argv,env={**os.environ,'GIT_NO_LAZY_FETCH':'1'},stdout=subprocess.PIPE,stderr=subprocess.PIPE)
(D/'original-tree.stdout').write_bytes(p.stdout);(D/'original-tree.stderr').write_bytes(p.stderr)
need(p.returncode==0,'original tree check exited zero')
need(p.stdout==('100644 blob '+original['git_blob']+'\t'+original['path']+'\0').encode(),'original immutable commit/path/blob membership')
certificates=re.findall(r'0x[0-9a-f]+',text)
need(len(certificates)==2 and certificates[0]==certificates[1],'original position and accepted contain same complete literal certificate')
cert=certificates[0]
position='ordinaryRows[96]? = some 5749 ∧\n    ordinaryCells[96]? = some '+cert
accepted='test .ordinary 5749 '+cert+' = true'
closed='(searchMode 5749 53 .ordinary).unresolved = 0'
for name,t in [('position',position),('accepted',accepted),('closed',closed)]:
 need('theorem '+name+' : '+t+' :=' in text,'original literal '+name+' signature')
need('single _ _ _ accepted' in text,'original closed proof invokes its accepted theorem')
claimfile=ROOT/'e1052-026b/row765/selection/claim.json';claim=json.loads(claimfile.read_text())
need(claim['scope']=='h3_ordinary5749_row765_segmented_026b','exact claimed leaf scope')
selectionfile=ROOT/'e1052-026b/row765/selection/selection.json';sel=json.loads(selectionfile.read_text());row=sel['manifest_row']
need((row['mode'],row['base'],row['original_index'],row['certificate'])==('ordinary',5749,96,cert),'independent original literal agrees with manifest-bound row')
packed=int(cert,16);need(packed%128==42,'original packed cutoff exponent42')
w=packed>>7;digits=[]
while w:
 if w&1:digits.append(8);w>>=1
 else:digits.append(1 if w&2 else 0);w>>=2
need(len(digits)==1120,'independently decoded1120 actions')
need(dict(collections.Counter(digits))=={0:95,1:392,8:633},'independently decoded opcode multiplicities')
body='''import lemmas.E1052Session026b.Row765.Final

/-!
# Independent literal contracts for original Erdős 1052 packet row 765

Session sess-20261214-0607-026b.
Transcribed independently from the immutable original:
61fa3e91347285df3e135ed9ecc204f34b9a0f56,
lemmas/E1052H3Ced9/remaining/CellOrdinary5749.lean,
Git blob c4693d694827d92c8f1104c60363ea7e230ed233.

The types use original definitions, original table index 96, base 5749,
search exponent 53, ordinary mode, and the complete original literal certificate.
Its cutoff is 2^42; the original search exponent remains 53.
No candidate-defined target, cursor, or certificate alias appears in a type.
This contract covers only the original row's position/accepted/closed triple.
Original search, certificate, and residual-interface credits are preserved.
-/

set_option autoImplicit false

namespace ExpectedTypes765

theorem position_exact :
    WitegRejectedCover.ordinaryRows[96]? = some 5749 ∧
      WitegNumericInstructions.ordinaryCells[96]? = some
        CERT :=
  E1052Session026b.Row765.position

theorem accepted_exact :
    WitegNumericInstructions.test WitegForest.Mode.ordinary 5749
        CERT = true :=
  E1052Session026b.Row765.accepted

theorem closed_exact :
    (WitegForest.searchMode 5749 53 WitegForest.Mode.ordinary).unresolved = 0 :=
  E1052Session026b.Row765.closed

end ExpectedTypes765
'''.replace('CERT',cert)
need(re.findall(r'0x[0-9a-f]+',body)==certificates,'contract uses two identical full original certificate literals')
need('set_option autoImplicit false' in body,'autoImplicit false')
need(body.count('theorem ')==3,'exactly three literal contracts')
need(body.count('E1052Session026b.Row765.position')==1 and body.count('E1052Session026b.Row765.accepted')==1 and body.count('E1052Session026b.Row765.closed')==1,'each candidate theorem only supplies its corresponding proof')
for block in re.findall(r'theorem\s+\w+\s*:(.*?)\s*:=',body,re.S):need('E1052Session026b' not in block and 'cursor' not in block,'contract type contains no candidate alias')
stripped=re.sub(r'/\-.*?\-/','',body,flags=re.S)
need(not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide)\b',stripped),'contract has no forbidden escape declaration or tactic')
out=D/'ExpectedTypes765.lean';out.write_text(body)
report={'schema':'e1052-original-literal-contract-review-v1','session_id':'sess-20261214-0607-026b','observed_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'ORIGINAL_LITERAL_ROW765_CONTRACT_SOURCE_REVIEW_PASS_PENDING_NATIVE_GATE','scope':claim['scope'],'claim_commit':'51dc663efd59a08283aa81890889fff1f8e10d61','original':original,'contract':{'path':str(out),**identity(out.read_bytes())},'original_literal_types':{'position':position,'accepted':accepted,'closed':closed},'input_bindings':{'claim':identity(claimfile.read_bytes()),'selection':identity(selectionfile.read_bytes())},'native_readonly_tree':{'argv':argv,'exit_code':p.returncode,'stdout_identity':identity(p.stdout),'stderr_identity':identity(p.stderr)},'encoded_actions':1120,'counts':dict(collections.Counter(digits)),'cutoff_exponent':42,'search_exponent':53,'fuel':32,'minimum_segments':35,'maximum_segments':64,'actual_segments':None,'pending_work_requirement':'The number35 is only the encoded-action lower bound. Continue zero-code pending work until the complete cursor is exactly([],0); no actual generation or acceptance inferred.','checks_passed':len(checks),'checks':checks,'blocking_findings':[],'review_script':identity(Path(__file__).read_bytes()),'native_execution':False,'proof_accepted':False,'remote_mutations':False,'limitations':['Only immutable original row765 position/accepted/closed is covered.','This is a source transcription and binding review, not Lean elaboration or kernel acceptance.','Actual full-cursor termination and native counts must come from the subsequently frozen generated candidate and unchanged verifier.']}
r=D/'literal-contract-review.json';r.write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'contract':{'path':str(out),**identity(out.read_bytes())},'review':{'path':str(r),**identity(r.read_bytes())},'checks_passed':len(checks)},indent=2))
