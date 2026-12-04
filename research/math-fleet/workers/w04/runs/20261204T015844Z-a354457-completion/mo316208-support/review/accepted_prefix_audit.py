"""Audit the accepted prefix's 250 exact paths, block coverage and kernel receipt."""
import ast,hashlib,json,re
from collections import Counter
from pathlib import Path
from finite_prefix_audit import check_path

def main():
    here=Path(__file__).resolve().parent;folder=here.parent/'prefix'
    sha=lambda raw:hashlib.sha256(raw).hexdigest()
    name='Prefix258.lean';raw=(folder/name).read_bytes();s=raw.decode()
    rraw=(folder/'prefix258-kernel-receipt.json').read_bytes();r=json.loads(rraw)
    log=(folder/'prefix258-kernel.log').read_bytes();olean=(folder/'Prefix258.olean').read_bytes()
    assert sha(raw)==r['source_sha256_before']==r['source_sha256_after']=='c481fead4c0456f2860e1f51eb4fbbcf2b6e43ee4047e93da7f42493b6d9c1b7'
    assert sha(log)==r['log_sha256'] and r['accepted'] and r['exit_code']==0 and not r['all_n_proof']
    assert log.decode().strip()=="'MO316208Prefix258.finite_8_257' depends on axioms: [propext, Classical.choice, Quot.sound]"
    stripped=re.sub(r'/\-.*?\-/','',s,flags=re.S);assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',stripped)
    paths=[(int(n),ast.literal_eval(p)) for n,p in re.findall(r'^noncomputable def path(\d+) : List Nat := (\[[^\n]+\])$',s,re.M)]
    want=list(range(8,258));assert [n for n,_ in paths]==want
    oldraw=(folder/'input/Prefix128.lean').read_bytes();old=ast.literal_eval(oldraw.decode().split('prefixPaths : List (List Nat) :=',1)[1].split('noncomputable def prefixSeed',1)[0].strip())
    for n,path in paths:
        assert path==(old[n-8] if n<=128 else json.loads((folder/f'witnesses129-257/n{n}.json').read_bytes())['path'])
        check_path(n,path)
    dispatch=re.findall(r'^  \| (\d+) => path(\d+)$',s,re.M)
    assert [(int(i),int(j)) for i,j in dispatch]==[(n,n) for n in want]
    blocks=[tuple(map(int,t)) for t in re.findall(r'^theorem block_(\d+)_(\d+) : checkBlock (\d+) (\d+)=true := by decide \+kernel$',s,re.M)]
    assert all(a==c and b+1==d for a,b,c,d in blocks)
    coverage=Counter(n for a,b,c,d in blocks for n in range(c,d));assert coverage==Counter(want)
    uses=[tuple(map(int,t)) for t in re.findall(r'exact block_sound (\d+) (\d+) block_(\d+)_(\d+) n',s)]
    assert uses==[(c,d,a,b) for a,b,c,d in blocks]
    squash=lambda s:''.join(s.split())
    assert squash("theorem finite_8_257 (n : Nat) (lo : 7<n) (hi : n≤257) : ∃ l : List Nat, l.Perm (List.range' 1 n) ∧ adjSum l=0") in squash(s)
    assert squash("(List.range b).all fun n => if a≤n then decide ((seed n).Perm (List.range' 1 n) ∧ adjSum (seed n)=0) else true") in squash(s)
    assert squash("exact ⟨seed n, of_decide_eq_true h⟩") in squash(s)
    print(json.dumps({'module':'MO316208Prefix258','theorem':'finite_8_257','source_sha256':sha(raw),'kernel_log_sha256':sha(log),'kernel_receipt_sha256':sha(rraw),'olean_sha256':sha(olean),
          'accepted_source_driver_sha256':sha((folder/'check_prefix258.py').read_bytes()),'whole_statement':'For every n : Nat with 7<n and n<=257, there is a List Nat permuting 1..n with original rational adjacent sum zero.',
          'cases':len(paths),'literal_paths_all_replayed':True,'old_121_match_pinned_prefix':True,'new_129_match_independent_JSON_replay':True,
          'kernel_blocks_inclusive':[[a,b] for a,b,c,d in blocks],'all_blocks_disjoint_exhaustive':True,'all_block_calls_bound_to_actual_proofs':True,
          'unique_terms':sum(n-1 for n in want),'kernel_exit':r['exit_code'],'kernel_seconds':r['elapsed_seconds'],'peak_rss_kib':r['max_rss_kib'],
          'log':log.decode().strip(),'registered_root_compiled':False,'guard_joined_compiled':False,'new_lean_invocation':False},indent=2))
if __name__=='__main__':main()
