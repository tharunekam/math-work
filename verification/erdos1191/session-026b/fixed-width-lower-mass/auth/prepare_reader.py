from pathlib import Path
import ast,difflib,hashlib,json
ROOT=Path('/workspace/scratch/448e01ac7b0a');BASE=ROOT/'e1191-026b/authenticate.py';D=ROOT/'e1191-026b/fixed-width/auth';P=ROOT/'e1191-026b/fixed-width/packet'
old=BASE.read_text();s=old;edits=[]
def replace(a,b,n=1):
 global s
 actual=s.count(a)
 if actual!=n:raise ValueError((a[:100],actual,n))
 s=s.replace(a,b);edits.append({'old':a,'new':b,'occurrences':n})
replace('"""Offline, independent authentication of the 026b native research gate.','"""Offline, independent authentication of the 026b fixed-width finite research gate.')
replace('REL = "verification/erdos1191/session-026b/late-annular/"','REL = "verification/erdos1191/session-026b/fixed-width-lower-mass/"')
replace('e1191-late-annular-026b','e1191-fixed-width-026b',4)
replace('505713819b2475f573a38e0eb87cd2b5e56258a2987c0df4f5e835ae9de505d1','02cee00212fc58ca60b3b6b0c40d2cdf253e37b2ccbf5e8d2a8dbbea0d181e75')
replace('EXTENSION = "8a3f885989e74f8525662f542ab9b3f9f9acdadd"','CLAIM = "521460f935db30a6334e84364af75f96de42f757"')
a=s.index('MODULES = [');b=s.index('EXECUTABLES = ',a)
replacement='''MODULES = [
    "EndpointTriangle", "DyadicMass", "EndpointScale", "lemmas.EndpointGapInvolution3727",
    "lemmas.AssignedHorizonWeightCCA8", "lemmas.AssignedProxyWeightCCA8",
    "LowAnnularWeightBridge0366", "W96WeightInput", "CodeEnergy", "UniformCounts",
    "lemmas.E1191Session026b.FixedWidthLowerMass", "ExpectedTypesFixedWidth026b"]
COUNTS = {"expected_dependency_modules": 10, "expected_target_modules": 12,
          "expected_generated_public_reports": 104, "expected_original_compile_reports": 18,
          "expected_setup_and_proof_command_count": 40, "expected_independent_expanded_contracts": 2,
          "expected_native_object_and_companion_count": 26}
CONTRACTS = {"ExpectedTypesFixedWidth026b":
             "ac562a439d3a3f5c49087a9655caab183be2646de0606188870b118b62a0c725"}
CONTROLS = ["source-bindings.json", "accepted-source-bindings.json", "dependency-provenance.json",
            "source_inventory.py", "check.py", "prepared-workflow.yml"]
'''
replace(s[a:b],replacement)
replace('"e1191-026b-independent-artifact-authentication-v1"','"e1191-fixed-width-026b-independent-artifact-authentication-v1"')
replace('"exact 31-module order"','"exact 12-module order"')
replace('m["extension_snapshot_commit"] == EXTENSION','m["new_claim_commit"] == CLAIM')
replace('                          ("extension-dependencies.json", "extension_dependencies_sha256"),\n','')
replace('''        need(m["sources"][:15] == accepted["sources"] and
             {n: m["audit_names"][n] for n in MODULES[:15]} == accepted["audit_names"], "unchanged accepted closure")
        need(m["sources"][15:28] == unique_json(self.controls["extension-dependencies.json"])["sources"], "legacy extension rows")''','''        need(m["sources"][:10] == accepted["sources"][:10] and
             {n: m["audit_names"][n] for n in MODULES[:10]} ==
             {n: accepted["audit_names"][n] for n in MODULES[:10]}, "unchanged first ten accepted dependency rows")''')
replace('''        need(sum(len(v) for v in m["audit_names"].values()) == 239 and
             sum(len(r["inventory"]["original_prints"]) for r in m["sources"]) == 66 and
             sum(len(m["audit_names"][n]) for n in CONTRACTS) == 10, "report and literal contract totals")''','''        need(sum(len(v) for v in m["audit_names"].values()) == 104 and
             sum(len(r["inventory"]["original_prints"]) for r in m["sources"]) == 18 and
             sum(len(m["audit_names"][n]) for n in CONTRACTS) == 2, "report and literal contract totals")''')
replace('auth["extension_snapshot_commit"] == EXTENSION','auth["ownership_claim_commit"] == CLAIM')
replace('len(cmds) <= 97','len(cmds) <= 40')
replace('len(rows) <= 31','len(rows) <= 12')
replace('''            need(len(rows) == 31 and len(self.cmds) == 97 and all(c["exit_code"] == 0 for c in self.cmds) and
                 len(reports) == 305 and len(native_rows) == 45, "complete native dimensions")''','''            need(len(rows) == 12 and len(self.cmds) == 40 and all(c["exit_code"] == 0 for c in self.cmds) and
                 len(reports) == 122 and len(native_rows) == 26, "complete native dimensions")''')
replace('results["successful_setup_and_proof_commands"] == 97','results["successful_setup_and_proof_commands"] == 40')
replace('len(self.names) == 421','len(self.names) == 192')
replace('    parser.add_argument("--preflight", action="store_true")','    parser.add_argument("--preflight", action="store_true")\n    parser.add_argument("--require-pass", action="store_true",\n                        help="Return failure unless the complete native gate is authenticated; retain every receipt.")')
replace('''    return 1 if audit.report["status"] == "REJECTED_OR_INCOMPLETE_EVIDENCE" else 0''','''    return 1 if (audit.report["status"] == "REJECTED_OR_INCOMPLETE_EVIDENCE" or
                 args.require_pass and audit.report["status"] != "AUTHENTICATED_COMPLETE_RESEARCH_GATE") else 0''')
compile(s,str(D/'authenticate.py'),'exec');(D/'authenticate.py').write_text(s)
(D/'minimal-reader.patch').write_text(''.join(difflib.unified_diff(old.splitlines(True),s.splitlines(True),fromfile='accepted-e1191/authenticate.py',tofile='fixed-width/auth/authenticate.py')))
(D/'exact-edits.json').write_text(json.dumps(edits,indent=2)+'\n')
def ident(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
# Static comparisons and independently recomputed complete artifact inventory; no artifact code/run.
a=ast.parse(old);b=ast.parse(s)
def functions(t):
 out={}
 for n in t.body:
  if isinstance(n,ast.FunctionDef):out[n.name]=ast.get_source_segment(old if t is a else s,n)
  if isinstance(n,ast.ClassDef):
   for m in n.body:
    if isinstance(m,ast.FunctionDef):out[n.name+'.'+m.name]=ast.get_source_segment(old if t is a else s,m)
 return out
fa,fb=functions(a),functions(b)
unchanged=[k for k in fa if fa[k]==fb[k]]
critical=['need','sha','git_blob','unique_json','safe_path','lean_inventory','axiom_reports','native_header','Audit.done','Audit.git','Audit.container','Audit.resources','Audit.run']
assert all(k in unchanged for k in critical)
manifest_raw=(P/'source-bindings.json').read_bytes();m=json.loads(manifest_raw)
assert hashlib.sha256(manifest_raw).hexdigest()=='02cee00212fc58ca60b3b6b0c40d2cdf253e37b2ccbf5e8d2a8dbbea0d181e75'
constants={n.targets[0].id:ast.literal_eval(n.value) for n in b.body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id in ['MODULES','COUNTS','CONTRACTS','CONTROLS']}
assert [r['module'] for r in m['sources']]==constants['MODULES'];assert all(m[k]==v for k,v in constants['COUNTS'].items())
accepted=json.loads((P/'accepted-source-bindings.json').read_text());assert m['sources'][:10]==accepted['sources'][:10]
assert {k:m['audit_names'][k] for k in constants['MODULES'][:10]}=={k:accepted['audit_names'][k] for k in constants['MODULES'][:10]}
assert sum(len(v) for v in m['audit_names'].values())==104
assert sum(len(r['inventory']['original_prints']) for r in m['sources'])==18
names=set(constants['CONTROLS'])|{'source-authentication.json','artifact-manifest.json'}
objects=set()
for row in m['sources']:
 names|={'sources/'+row['stage_path'],'audits/Audit_'+row['module'].replace('.','_')+'.lean'}
 base='objects/'+row['stage_path'][:-5]+'.olean';objects.add(base)
 if row['native_module_companions_expected']:objects|={base+'.private',base+'.server'}
prov=json.loads((P/'dependency-provenance.json').read_text())
extraction={'extraction/W96WeightInput.lean','source-extraction.json'}|{'extraction/'+Path(x['candidate_path']).name for x in prov['extraction_inputs']}|{'extraction/regenerate.'+x for x in ['stdout','stderr','resources']}
names|=extraction|{'commands.json','module-results.json','runtime-archive.json','runtime-executables.json','runtime-pins.json','lake-manifest.json','lean-toolchain'}|objects
commands=['runtime-download','runtime-extract','runtime-version','mathlib-cache']+[r['module'].replace('.','_')+suf for r in m['sources'] for suf in ['-compile','-axioms','-kernel']]
names|={cmd+'.'+suf for cmd in commands for suf in ['stdout','stderr','resources']}
assert len(objects)==26 and len(commands)==40 and len(names)==192
for name in constants['CONTRACTS']:
 row=next(r for r in m['sources'] if r['module']==name);assert row['candidate_sha256']==constants['CONTRACTS'][name] and len(m['audit_names'][name])==2
# Compile and evaluate only the final exit-expression over labeled status/flag combinations.
main=next(n for n in b.body if isinstance(n,ast.FunctionDef) and n.name=='main');expr=next(n.value for n in main.body if isinstance(n,ast.Return));code=compile(ast.Expression(body=expr),'<exit predicate>','eval')
class Obj:pass
exit_cases=[]
for status,want_optional,want_required in [('AUTHENTICATED_COMPLETE_RESEARCH_GATE',0,0),('AUTHENTICATED_FAILED_RESEARCH_PREFIX',0,1),('SOURCE_PREFLIGHT_ONLY_NO_NATIVE_ACCEPTANCE',0,1),('REJECTED_OR_INCOMPLETE_EVIDENCE',1,1)]:
 for flag,want in [(False,want_optional),(True,want_required)]:
  audit=Obj();audit.report={'status':status};args=Obj();args.require_pass=flag;actual=eval(code,{}, {'audit':audit,'args':args});assert actual==want;exit_cases.append({'status':status,'require_pass':flag,'exit':actual})
report={'schema':'e1191-fixed-width-reader-preparation-v1','status':'SYNTAX_AND_STATIC_DIMENSIONS_PASS_PENDING_PEER_REVIEW','original_reader':{'path':str(BASE),**ident(BASE.read_bytes())},'reader':{'path':str(D/'authenticate.py'),**ident((D/'authenticate.py').read_bytes())},'delta':ident((D/'minimal-reader.patch').read_bytes()),'manifest':ident(manifest_raw),'unchanged_function_bodies':unchanged,'required_critical_functions_identical':critical,'dimensions':{'modules':12,'generated_reports':104,'original_reports':18,'all_reports':122,'commands':40,'contracts':2,'objects':26,'complete_zip_members':192},'complete_expected_member_inventory':sorted(names),'command_plan':commands,'exit_predicate_cases':exit_cases,'claim_commit':'521460f935db30a6334e84364af75f96de42f757','original_first_ten_rows_identical':True,'source_or_artifact_authentication_executed':False,'lean_executed':False,'remote_mutations':False,'limits':['This preparation only parses and compares reader source, constructs the expected inventory, and evaluates the non-native final exit predicate.','No actual ZIP, metadata, command, object, kernel result or proof is authenticated here.','The genuine actual packet must be authenticated later with --require-pass to qualify as completion.']}
(D/'preparation-review.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'reader':report['reader'],'preparation_review':ident((D/'preparation-review.json').read_bytes()),'unchanged_functions':len(unchanged),'members':len(names)},indent=2))
