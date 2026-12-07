"""Reconcile the complete, disjoint 83-way signed native exclusion and its original-coordinate trigger."""
import hashlib,json,sys
from pathlib import Path
p=Path(__file__).resolve().parent;old=p.parent/'verified-15766';j891=p.parent/'normal-891'
def load(f):return json.loads(f.read_bytes())
def sha(b):return hashlib.sha256(b).hexdigest()
geo=load(old/'geometry.json');orig=geo['all_eligible_group45_marks'];assert len(orig)==83
check83=load(p/'checked-83.json');assert check83['complete_eligible_row_ids']==[r['id'] for r in orig]
trigger=load(p/'checked-triggers.json');assert trigger['fixed_native_markings']['0']['eligible_original_ids']==[4577,4579] and trigger['fixed_native_markings']['19']['eligible_original_ids']==[427,428]
pins={};ledger={}
def add(i,n,leaves,signed_only,checksum,source):
    assert isinstance(n,int) and 0<leaves<=n and 0<=signed_only<=leaves and len(checksum)==64 and i not in ledger
    ledger[i]={'id':i,'nodes':n,'empty_domains':leaves,'signed_only_terminals':signed_only,'preorder_sha256':checksum,'verified_commit':source}
early=load(old/'coverage-after-17.json')
early2=load(old/'complete-stock-replay-17.json');numerics={r['id']:r for r in early2['rows']}
for r in early['all_certified_group45_cases']:
    i=r['id'];s=numerics[i];assert r['nodes']==s['nodes'] and r['empty_mandatory_domains']==s['empty_groups']
    add(i,s['nodes'],s['empty_groups'],s['leaves_with_unsigned_candidate'],r['preorder_raw_sha256'],'e37992636604a8257d7d63fd25ad08e0a8116210')
h1455=load(old/'normal-1455-complete.json')
for r in h1455['case_receipts']:
    s=r['replay'];add(r['id'],r['nodes'],s['empty_groups'],s['leaves_with_unsigned_candidate'],r['raw_sha256'],r['commit'])
c891=load(j891/'complete-normal-891.json')
for h in c891['complete_new_host_records']:
    for r in h['rows']:
        s=r['replay'];add(r['id'],s['nodes'],s['empty_groups'],s['leaves_with_unsigned_candidate'],r['raw_sha256'],'c51bbc826a288b0fac23a2fa4b17c3e1810bc488')
assert len(ledger)==42 and sum(r['nodes'] for r in ledger.values())==32392660 and sum(r['empty_domains'] for r in ledger.values())==17374833
closed=[];before=41
for host in [112844,111334,1205,1208]:
    r=load(p/f'host-{host}-complete.json')
    receipt=p/f'public-readback-{host}.json'
    if '--check-counts-only' in sys.argv and not receipt.exists(): receipt=p/f'public-readback-{host}-cpp.json'
    download=load(receipt)
    assert r['prior_mark_count']==before and r['remaining_mark_count']==before-len(r['original_marks'])
    before=r['remaining_mark_count'];assert r['decisions']==download['verified_nodes']
    for i in r['original_marks']:
        pr=load(p/str(i)/'proof.json');s=pr['direct_cpp_replay'];assert pr['size']==s['nodes']==download['preorders_rebuilt'][str(i)]
        add(i,s['nodes'],s['empty_groups'],s['leaves_with_unsigned_candidate'],pr['raw_sha256'],download['pin'])
    pins[host]=download['pin'];closed.append(r)
assert len(ledger)==83 and before==0 and closed[-1]['antecedent_impossible']
assert set(ledger)=={r['id'] for r in orig}
coords={r['id']:r for r in orig}
for i,row in ledger.items():
    row['secondary_physical_host']=coords[i]['host'];row['quadrangle']=coords[i]['quadrangle']
result={'sample':323,'scope':'Any regular translation extension of the original partially specified specimen, using the authenticated native and physical premises.',
        'unconditional_signed_incompatibilities':[[[112,1637],[889,261]],[[112,1637],[255,1357]],[[112,1637],[255,1895]]],
        'qualified_conclusion_D112_1637':{'forbidden_D889':[261],'forbidden_D255':[1357,1895],'excluded_primary_physical_host':15766,'excluded_primary_short_quadrangle':325},
        'reciprocal_given_D889_261':{'forbidden_D112':[1637]},'original_native_noncoexistences':{'native0':[4577,4579],'native19':[427,428],'all_four_pairings_impossible':True},
        'conditional_long_families':[{'qualified_by':[112,1637],'total':261,'three_arms':[889,1123,1357]},{'qualified_by':[112,1637],'total':1357,'three_arms':[255,874,1129]},{'qualified_by':[112,1637],'total':1895,'three_arms':[255,874,1129]}],
        'converse_long_family':{'qualified_by':[889,261],'total':1637,'three_arms':[112,801,944]},
        'counting_scope':'Three incompatible normalized families under D112 and one reciprocal family under D889. No absolute unary follows.',
        'complete_original_mark_count':83,'distinct_secondary_geometries':len({r['host'] for r in orig}),'whole_initial_strata':[17,2,23,41],
        'total_checked_nodes':sum(x['nodes'] for x in ledger.values()),'total_terminal_empty_domains':sum(x['empty_domains'] for x in ledger.values()),
        'total_terminal_domains_with_unsigned_candidates':sum(x['signed_only_terminals'] for x in ledger.values()),
        'normal1173_root_count':sum(len(x['original_marks']) for x in closed),'normal1173_nodes':sum(x['decisions'] for x in closed),
        'normal1173_empty_mandatory_domains':sum(x['terminal_empty_domains'] for x in closed),'normal1173_input_prefixes':sum(x['initial_resume_prefixes_checked'] for x in closed),
        'normal1173_signed_only_terminal_domains':sum(x['signed_only_terminals'] for x in closed),'open_prefixes':[],
        'host_commits':pins,'earlier_normal891_commit':'c51bbc826a288b0fac23a2fa4b17c3e1810bc488','earlier_normal1455_commit':'b2ac2799ba8734e98569fcec4f201a509f81c1bd','earlier17_commit':'e37992636604a8257d7d63fd25ad08e0a8116210',
        'underlying_companion_data':'7b370ed323ba10e43c14cf26323506064bd6e768','original_catalogue':'fc63c5fd936c75f0c83baa36f3ac477bdaaa1106',
        'bare_signed_master':'561ba89bd1e3231397505032bdf31fd02fa9d77b','native_59984_commit':'29404cd6ed5e1e34980068ddb9c6af26f12ac82e','native_59984_decoder':'ad7f88ed778f94e56456eb98dde02c8418fa32fe','all_83_original_coordinates':'original-83-physical-coordinates.json','first_complete_replay':load(p/'public-readback-first-complete.json')['pin'],'original_signed_trigger_audit':trigger,'original_marks':[ledger[i] for i in sorted(ledger)]}
assert result['normal1173_input_prefixes']==3703 and result['distinct_secondary_geometries']==16 and result['normal1173_root_count']==41
if '--check-counts-only' not in sys.argv: (p/'complete-83.json').write_text(json.dumps(result,indent=2)+'\n')
assert (result['total_checked_nodes'],result['total_terminal_empty_domains'])==(65775683,35329966)
print('Total signed-only leaves',result['total_terminal_domains_with_unsigned_candidates'])
print(result['total_checked_nodes'],result['total_terminal_empty_domains'],result['normal1173_nodes'],result['normal1173_empty_mandatory_domains'])
