"""Verify lower phase capacity and existing finite-prefix identity without compiling."""
import ast
import hashlib
import json
import re
from fractions import Fraction
from pathlib import Path


def main():
    folder=Path(__file__).parent;data=json.loads((folder/'lower-inputs.json').read_text());ident={}
    for name,row in data.items():
        src=row['content'].encode();blob=hashlib.sha1(f'blob {len(src)}\0'.encode()+src).hexdigest();assert blob==row['git_blob']
        ident[name]={'git_blob':blob,'sha256':hashlib.sha256(src).hexdigest(),'bytes':len(src)}
    cpp=data['search.cpp']['content'];lift=data['lift48.py']['content'];flex=data['flex.py']['content'];assembly=data['assemble_orbits.py']['content']
    nums=lambda x:tuple(map(int,re.search(r' '+x+r' = \{([^}]+)\}',cpp)[1].split(',')))
    tail,head=nums('tail'),nums('head');assert 'out.size()>=64' in cpp and 'cap=t+15;' in cpp and 'max(si+so)+14' in flex
    seams_node=next(node for node in ast.parse(lift).body if isinstance(node,ast.Assign) and node.targets[0].id=='SEAMS')
    first={v%48:v for name,a,b,word in ast.literal_eval(seams_node.value) for v in word};assert len(first)==48
    assert 'start=t0+high[\'C\']+8*args.min_m' in assembly
    lowin={2,6,8,12,20,24,52};lowout={5,8,14,16,18,46};eligible_even=set(range(2,39,2))
    def lower(t):
        dom=range(1,t+16)
        free=lambda v,offsets:all(v<t+k or (v-t-k)%8 for k in offsets)
        return {v for v in dom if free(v,tail)},{v for v in dom if free(v,head)}
    phases=[]
    for t in range(61,69):
        ro,ci=lower(t);assert lowout<=ro and lowin<=ci and eligible_even<=ro&ci
        # Each admissible extra F introduces one new incoming label, each R one
        # new outgoing. A label appearing on both sides is counted in each.
        sizes=[]
        for q in range(5):
            nr=len(ro)-len(lowout)-q;nc=len(ci)-len(lowin)-q
            assert nr==nc==t-5-q and 0<nr<64;sizes.append(nr)
        assert all(v-t<first[(v-t)%48] for v in lowin|lowout|eligible_even)
        phases.append({'t':t,'directionally_free_named_in':sorted(lowin&ci),'directionally_free_named_out':sorted(lowout&ro),
                       'all_optional_even_2_to_38_free_in_and_out':True,'fixed_under_lift':True,'sizes_by_q0_to_q4':sizes})
    # This is the first consecutive window in which all fixed directions work.
    assert all(any(not (lowout<=lower(t)[0] and lowin<=lower(t)[1]) for t in range(s,s+8)) for s in range(1,61))
    prefix=data['lean/frozen-prefix128/Prefix128.lean']['content'];receipt=json.loads(data['lean/frozen-prefix128/receipt.json']['content']);assert receipt['source_sha256']==ident['lean/frozen-prefix128/Prefix128.lean']['sha256'] and receipt['exit']==0
    paths=ast.literal_eval(prefix.split('prefixPaths : List (List Nat) :=',1)[1].split('noncomputable def prefixSeed',1)[0].strip());assert len(paths)==121
    for n,path in enumerate(paths,8):
        assert sorted(path)==list(range(1,n+1));assert sum(Fraction(1,a*a-b*b) for a,b in zip(path,path[1:]))==0
    assert 'theorem finite_8_128 (n : Nat) (lo : 7<n) (hi : n≤128) : NaturalWitness n' in prefix
    report={'repository':'tharunekam/math-work','owner_commit':'302e8759166e292496f59bc82d2e23027ff908be',
            'owner_directory':'research/math-fleet/workers/w09/runs/20261203T2325Z-continuation/mo316208/checkpoint-0128/lowcap-bridges',
            'sources':ident,'C':181,'lower_start_argument':61,'first_eight_directionally_available_phases':phases,'default_start':66,
            'lower_counts_at_default_q0':[len(lower(t)[0])-6 for t in range(66,74)],'maximum_supported_count':63,
            'lower_forests_generated':0,'size_scope':'The input slots are legal for all q=0..4; existence and enumeration of lower forests are separate obligations.',
            'base':{'m_min':2,'n_start':181+61+16,'inclusive_48_base_window':[258,305]},
            'existing_prefix':{'inclusive_range':[8,128],'explicit_lists_replayed_in_exact_rationals':121,'owner_kernel_exit':receipt['exit'],
             'owner_declared_axioms':receipt['axiom_audit'],'compiler':receipt['compiler'],'new_compilation':False},
            'additional_prefix_for_this_construction':[129,257],'additional_count':129}
    print(json.dumps(report,indent=2))


if __name__=='__main__':main()
