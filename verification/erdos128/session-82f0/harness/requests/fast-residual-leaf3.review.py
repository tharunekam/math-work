from pathlib import Path
import datetime,hashlib,json,re,subprocess,difflib
R=Path('/workspace/scratch/91ecf0fdc17d/proofscope-82f0');O=Path(__file__).resolve().parent;H=R/'verification/erdos128/session-82f0/harness';SRC='61d4523bb411628e567e8174ed35d951dad2af04'
def b(x):return {'bytes':len(x),'sha256':hashlib.sha256(x).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(x)).encode()+b'\0'+x).hexdigest()}
def show(p):return subprocess.check_output(['git','show',SRC+':'+p],cwd=R)
def dump(p,x):p.write_bytes((json.dumps(x,indent=2,sort_keys=True)+'\n').encode())
old=json.loads((H/'requests/compact-leaf3-simp-order-fix.json').read_bytes());q=json.loads(json.dumps(old));q['source_commit']=SRC;q['source_tree']=subprocess.check_output(['git','rev-parse',SRC+'^{tree}'],cwd=R).decode().strip()
for e in q['modules']+q['data']:assert b(show(e['path']))=={k:e[k] for k in ['bytes','sha256','git_blob']}
for name in ['FastResidual','FastResidualTiny','FastResidualProbe']:
 p='lemmas/E128Session82f0/Compact/'+name+'.lean';q['modules'].append({'module':'E128Session82f0.Compact.'+name,'path':p,**b(show(p))})
assert q['modules'][-1]['sha256']=='134bf23492de1605b4e2d236d82f4fc854de3aa672e788e84e0c6a60e9f521a3'
assert q['modules'][-3]['sha256']=='9f7569784aa8a784436310e6591cab61de1d84e7b33521fa71e4114c1da98bf7'
s=old['contract']['content'];assert s.count('import E128Session82f0.Compact.Leaf3')==1 and s.count('E128Session82f0.Compact.leaf3 w hw')==1
new=s.replace('import E128Session82f0.Compact.Leaf3','import E128Session82f0.Compact.FastResidualProbe').replace('E128Session82f0.Compact.leaf3 w hw','E128Session82f0.Compact.FastResidual.leaf3 w hw')
assert new.count('/-')==new.count('-/')
probe=show('lemmas/E128Session82f0/Compact/FastResidualProbe.lean').decode();prior=show('lemmas/E128Session82f0/Compact/Leaf3.lean').decode();statement=lambda s:s.split('theorem leaf3 ',1)[1].split(' := by',1)[0]
assert statement(probe)==statement(prior)
assert 'leaf_sound leaf3System leaf3Graph leaf3Data fastLeaf3_checked w hw hs' in probe
proof=probe.split('theorem leaf3 ',1)[1];assert not re.search(r'(?<![\w])leaf3_checked(?![\w])',proof)
assert 'checkLeafFast_sound leaf3System leaf3Graph leaf3Data fastLeaf3_computed' in probe
q['contract']={'module':'E128Expected82f0','content':new,**b(new.encode())};q['theorems']=['E128Session82f0.Compact.FastResidual.compute_entry','E128Session82f0.Compact.FastResidual.checkLeafFast_sound','E128Session82f0.Compact.FastResidual.fastLeaf3_computed','E128Session82f0.Compact.FastResidual.fastLeaf3_checked','E128Session82f0.Compact.FastResidual.leaf3']
q['scope']='Structural-list residual computation on the same accepted conditional3/8 leaf3 with all original twenty independent bounds, heavy condition and seven signed branch premises; no full donor or full-domain claim.';q['whole_domain_binding']=False;q['registered_stock_verdict']=None;q['support_level']='conditional_leaf_timing_comparison'
review={'observed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_commit':SRC,'reviewer':'ChatGPT, OpenAI GPT-6 Astra Pro','original_accepted_leaf_run':48920169710,'accepted_generic_run':48923309448,'source_probe':q['modules'][-1],'source_generic':q['modules'][-3],'original_all_selected_sources_and_data_byte_identical':True,'original_leaf3_statement_exactly_unchanged':True,'literal_guard_changes_only':['import Compact.FastResidualProbe instead of Compact.Leaf3','invoke Compact.FastResidual.leaf3 instead of Compact.leaf3'],'literal_guard_old':old['contract'],'literal_guard_new':q['contract'],'new_integer_computation':'decide +kernel on checkLeafFast leaf3System leaf3Graph leaf3Data = true','new_checked_proof':'accepted generic checkLeafFast_sound applied to fastLeaf3_computed','final_sound_proof':'original leaf_sound applied to fastLeaf3_checked; only accepted sourceFacet/normal/mass/energy realization bridges reused','old_leaf3_checked_and_old_leaf3_proofs_not_invoked':True,'scope':q['scope'],'whole_domain_binding':False,'registered_stock_verdict':None}
reviewpath='verification/erdos128/session-82f0/harness/requests/fast-residual-leaf3.review.json';dump(O/'probe.review.json',review);q['independent_contract_review']={'path':reviewpath,**b((O/'probe.review.json').read_bytes())};dump(O/'probe.request.json',q);(O/'probe.expected.lean').write_bytes(new.encode());(O/'probe.guard.diff').write_text(''.join(difflib.unified_diff(s.splitlines(True),new.splitlines(True),fromfile='accepted-compact-leaf3',tofile='same-literal-fast-residual-leaf3')))
active={'alpha':'3/8','attempt':'fast-residual-accepted-leaf3-1','request':'verification/erdos128/session-82f0/harness/requests/fast-residual-leaf3.json','request_sha256':b((O/'probe.request.json').read_bytes())['sha256'],'source_commit':SRC,'scope':q['scope'],'whole_domain_binding':False,'registered_stock_verdict':None};dump(O/'probe.active-draft.json',active)
print(json.dumps({'request':b((O/'probe.request.json').read_bytes()),'guard':b(new.encode()),'review':b((O/'probe.review.json').read_bytes()),'module_count':len(q['modules']),'active_still_unchanged':True},indent=2))
