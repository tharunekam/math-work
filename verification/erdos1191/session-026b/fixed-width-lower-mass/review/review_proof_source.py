from pathlib import Path
import datetime,hashlib,json,os,re,subprocess
ROOT=Path('/workspace/scratch/448e01ac7b0a');D=ROOT/'e1191-026b/fixed-width';S=D/'source/FixedWidthLowerMass.lean';R=D/'review';C=D/'claim-preparation'
checks=[]
def need(b,label):
 checks.append({'label':label,'passed':bool(b)})
 if not b:raise ValueError(label)
def ident(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
s=S.read_text();sid=ident(S.read_bytes());need(sid=={'bytes':11411,'sha256':'6cd37df81488b7af270883e1882bdbbc316ea421c44d7ec0d298b4f8dbd99bd8','git_blob':'36378eaafb81b55e1b3c510dee2bffcf5827a9bb'},'frozen candidate bytes/hash/blob')
proposal=json.loads((C/'claim-packet.json').read_text());ctx=json.loads((C/'source-context.json').read_text());contract=(R/'ExpectedTypesFixedWidth026b.lean').read_text();contractid=ident((R/'ExpectedTypesFixedWidth026b.lean').read_bytes())
need(contractid['sha256']=='ac562a439d3a3f5c49087a9655caab183be2646de0606188870b118b62a0c725','previously independent contracts remain unchanged')
for key,name in [('proposed_core_contract','low_annular_proxy_mass_from_upper_mean'),('proposed_specialization_contract','low_annular_proxy_mass_fixed_width')]:
 m=re.search(r'^theorem '+name+r'\n(.*?) := by',s,re.M|re.S);need(m is not None,name+' public declaration exists')
 decl='theorem '+name+'\n'+m.group(1);need(decl==proposal[key],name+' all public binders and conclusion byte-match claim')
 need(decl.replace('theorem '+name,'theorem '+name+'_exact',1)+' :=' in contract,name+' matches independently frozen literal contract')
need(re.findall(r'^theorem (\w+)',s,re.M)==['low_annular_proxy_mass_from_upper_mean','low_annular_proxy_mass_fixed_width'],'exact two public theorems')
need(re.findall(r'^private theorem (\w+)',s,re.M)==['finite_minimum_square','two_pow_square','scaled_count_lower','prefix_square_lower','absorb_initial_prefix'],'exact five private proof helpers')
need(re.findall(r'^import (.+)$',s,re.M)==['Mathlib','CodeEnergy','UniformCounts','LowAnnularWeightBridge0366'],'exact declared original dependencies')
need(re.findall(r'^set_option (.+)$',s,re.M)==['autoImplicit false','relaxedAutoImplicit false'],'only auto-implicit disabling options')
stripped=re.sub(r'/\-.*?\-/','',s,flags=re.S)
need(not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac)\b|#(?:eval|check|print)|debug\.skipKernelTC',stripped),'no unfinished proof or escape declaration/tactic')
need(not re.search(r'^(?:variable|axiom|opaque|def|instance|abbrev)\b',stripped,re.M),'no hidden target definitions/variables/instances')
need(16672==4*4168 and 66688==16*4168 and 33344==2*16672,'exact coefficient arithmetic')
context_rows=[]
for row in ctx['files'][:3]:
 p=C/row['local_path'];i=ident(p.read_bytes());need(all(i[k]==row[k] for k in i),'original dependency bytes/hash/blob '+row['path']);context_rows.append(row)
argv=['git','--no-replace-objects','-C',str(ROOT/'math-work'),'ls-tree','-r','-z','3947e3a8482b717a8cba7cd2cfc99e66a7d31364','--',*[x['path'] for x in context_rows]]
g=subprocess.run(argv,env={**os.environ,'GIT_NO_LAZY_FETCH':'1'},stdout=subprocess.PIPE,stderr=subprocess.PIPE);(R/'original-input-tree.stdout').write_bytes(g.stdout);(R/'original-input-tree.stderr').write_bytes(g.stderr)
need(g.returncode==0,'native read-only original tree check exit0');entries={x.split(b'\t',1)[1].decode():x.split(b'\t',1)[0].decode() for x in g.stdout.split(b'\0') if x}
for row in context_rows:need(entries.get(row['path'])=='100644 blob '+row['git_blob'],'exact original commit/path/blob '+row['path'])
def private_block(text,name):
 start=text.index('private theorem '+name);ends=[i for x in ['\n\n/--','\n\nprivate theorem','\n\ntheorem'] if (i:=text.find(x,start+1))!=-1];return text[start:min(ends)]
old=(C/'LowAnnularProxyMass0366.lean').read_text();copied=[]
for name in ['finite_minimum_square','two_pow_square','scaled_count_lower']:
 a=private_block(old,name);b=private_block(s,name);need(a==b,'inherited private declaration/proof byte-identical '+name);copied.append({'name':name,**ident(a.encode())})
bridge=(C/'LowAnnularWeightBridge0366.lean').read_text();critical=(C/'UniformCounts.lean').read_text()
need('prefixMass b i j K ≤\n      2 * proxyMass b i j K + 2 ^ (K - i) * count b i' in bridge,'original exact excluded-prefix bridge retained')
need('k*(count b k)^2 ≤ (1067008*m^2*M^2+1)*4^k' in critical,'original critical upper count coefficient retained')
need('Erdos1191.UniformCounts.critical_upper b code m M J i late lower upper' in s,'candidate invokes exact original upper-mean interface')
need('LowAnnularWeightBridge0366.annular_prefix_le_proxy b i j K hij hjK' in s,'candidate retains exact actual correction rather than coarse bridge')
closure=ctx['existing_gate_first10_dependencies'];available=set()
for row in closure:
 need(set(row['internal_imports']).issubset(available),'original dependency closure in topological order '+row['module']);available.add(row['module'])
need({'CodeEnergy','UniformCounts','LowAnnularWeightBridge0366'}.issubset(available),'full import closure includes all three non-Mathlib dependencies')
manual=[
{'topic':'Prefix lower bound','reason':'Inherited scaled_count_lower gives X<=C*f(t)^2 on every t in Ico i j, with C=4168*m^2*j and X=4^K. Inherited finite_minimum_square and card_Ico yield (j-i)^2*X<=C*S^2. late and i<=t supply t>=J without strengthening the public lower mean.'},
{'topic':'Exact correction','reason':'The original annular_prefix_le_proxy gives S<=2*W+E with E=2^(K-i)*count(b,i). No prescribed mass or new count profile is assumed.'},
{'topic':'Upper scaling','reason':'critical_upper gives i*count(b,i)^2<=A*4^i. Multiplying by4^(K-i), using i<=j<=K and (2^(K-i))^2=4^(K-i), gives i*E^2<=A*4^K. A is exactly1067008*m^2*M^2+1.'},
{'topic':'Absorption zero cases','reason':'n=0 gives zero left-hand side directly. Otherwise n>0 and X>0 force C>0 from the prefix bound. i>0 follows from late. Positive m is not a public or hidden premise.'},
{'topic':'Absorption contradiction','reason':'If E>2*W, then (2*W+E)^2<4*E^2. Multiplication by C*i is strict because C,i>0. Conversely upper and4*C*A<=n^2*i imply C*i*(2*E)^2<=n^2*i*X<=C*i*(2*W+E)^2, contradicting that strict inequality. Thus E<=2*W and the prefix bound is at most16*C*W^2.'},
{'topic':'General constants','reason':'4*C*A=16672*m^2*A*j and16*C=66688*m^2*j exactly, matching the unmodified claimed width premise and conclusion.'},
{'topic':'Fixed width','reason':'For j=i+w and w<=i, j<=2*i. The fixed premise33344*m^2*A<=w^2 therefore implies16672*m^2*A*j<=w^2*i. Natural subtraction i+w-i=w is exact, yielding the second claimed conclusion.'},
{'topic':'Boundary and scope','reason':'The proof does not assume positive m or a desired proxy-mass bound; zero-width and degenerate coefficient cases are handled internally. The fixed width is independent of i for fixed m,M. No assertion resolves the separate isolation/close-pair obstruction or proves the registered root.'}
]
report={'schema':'e1191-fixed-width-independent-proof-source-review-v1','status':'SOURCE_AND_MATHEMATICAL_REVIEW_PASS_NATIVE_GATE_REQUIRED','utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'session_id':'sess-20261214-0607-026b','scope':proposal['scope_id'],'claim_commit':'521460f935db30a6334e84364af75f96de42f757','candidate':{'path':str(S),**sid},'independent_contract':{'path':str(R/'ExpectedTypesFixedWidth026b.lean'),**contractid},'checks_passed':len(checks),'checks':checks,'mathematical_review':manual,'original_source_bindings':context_rows,'inherited_private_blocks':copied,'required_original_dependency_modules':[x['module'] for x in closure],'original_tree':{'argv':argv,'exit_code':g.returncode,'stdout':ident(g.stdout),'stderr':ident(g.stderr)},'review_script':ident(Path(__file__).read_bytes()),'blocking_findings':[],'lean_executed':False,'proof_accepted':False,'remote_mutations':False,'remaining_required_gates':['Compile original ten-module dependency closure plus exact candidate and independent expected-types module on pinned Lean/Mathlib.','Audit named original/candidate/contract declarations for only standard axioms.','Perform genuine native kernel replay with exact source/object/command binding and preserve any failed prefix.'],'limitations':['This is independent source and mathematical reasoning review; Lean elaboration and kernel acceptance have not occurred here.','The exact two finite helper propositions are reviewed. Original root/H2, diagonal/isolation, and close-pair correlation remain outside this scope.']}
out=R/'proof-source-review.json';out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'path':str(out),**ident(out.read_bytes()),'checks':len(checks)},indent=2))
