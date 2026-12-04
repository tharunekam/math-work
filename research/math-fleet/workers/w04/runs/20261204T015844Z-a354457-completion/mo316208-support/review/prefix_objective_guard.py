"""Compare prefix, pinned objective and owner definitions modulo notation and binders."""
import hashlib,json,re,subprocess
from pathlib import Path

HERE=Path(__file__).resolve().parent
WORK=HERE.parents[1]
PIN='302e8759166e292496f59bc82d2e23027ff908be'
BASE='research/math-fleet/workers/w09/runs/20261203T2325Z-continuation/mo316208/checkpoint-0128/lowcap-bridges/lean'
CHUNK={'owner_core':'frozen-0123/ObjectiveCore.lean','owner_objective':'frozen-0123-supplement/Objective48.lean',
       'owner_official':'frozen-0123-supplement/S_mo_316208.lean','owner_raw':'frozen-0123-supplement/Raw48.lean'}

def normalize(text):
    return ''.join(text.replace('ℚ','Rat').replace('ℕ','Nat').split())

def main():
    docs={};src={}
    def register(key,raw,path):
        docs[key]=raw.decode();src[key]={'path':str(path),'sha256':hashlib.sha256(raw).hexdigest(),
            'git_blob':hashlib.sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest()}
    for key,p in CHUNK.items():
        path=f'{BASE}/{p}';raw=subprocess.check_output(['git','-C',str(WORK/'w04-support'),'show',f'{PIN}:{path}'])
        register(key,raw,path)
    for key,p in [('registered','input/registered-statement.lean'),('prefix','Prefix258.lean')]:
        path=HERE.parent/'prefix'/p;register(key,path.read_bytes(),p)
    reference=normalize("def adjSum (l : List Nat) : Rat := (List.zipWith (fun x y : Nat => 1 / ((x : Rat) ^ 2 - (y : Rat) ^ 2)) l l.tail).sum")
    for key,name,binder in [('owner_core','naturalSum','xs'),('prefix','adjSum','l'),('registered','adjSum','l'),('owner_official','adjSum','l')]:
        m=re.search(r'^def '+name+r'\s*\([^\n]+\n\s*\(List\.zipWith[^\n]+',docs[key],re.M)
        assert m,(key,name)
        actual=re.sub(r'\b'+re.escape(binder)+r'\b','l',m[0].replace('def '+name,'def adjSum',1))
        assert normalize(actual)==reference,(key,actual)
    witness=normalize("def NaturalWitness (n : Nat) : Prop := ∃ xs : List Nat, xs.Perm (List.range' 1 n) ∧ naturalSum xs=0")
    assert witness in normalize(docs['owner_core'])
    assert normalize('theorem naturalSum_eq_official (xs : List Nat) : naturalSum xs = OMA.S_mo_316208.adjSum xs := rfl') in normalize(docs['owner_objective'])
    assert normalize('theorem main : ∀ n : ℕ, 7 < n → ∃ l : List ℕ, l.Perm (List.range\' 1 n) ∧ adjSum l = 0') in normalize(docs['registered'])
    assert normalize('(small : ∀ n : Nat, 7<n → n<start → NaturalWitness n)') in normalize(docs['owner_raw'])
    assert normalize("theorem finite_8_257 (n : Nat) (lo : 7<n) (hi : n≤257) : ∃ l : List Nat, l.Perm (List.range' 1 n) ∧ adjSum l=0") in normalize(docs['prefix'])
    guard=HERE/'PrefixObjectiveGuard.lean'
    print(json.dumps({'owner_commit':PIN,'sources':src,'matching_adjSum_body':reference,'matching_full_NaturalWitness':True,
          'owner_existing_naturalSum_eq_official_proof':'rfl','bridge_bounds':'n<258 implies n≤257 by omega',
          'importable_guard_sha256':hashlib.sha256(guard.read_bytes()).hexdigest(),
          'guard_module':'PrefixObjectiveGuard.lean','guard_checks':['prefix adjSum to owner naturalSum by rfl','prefix adjSum to official adjSum by rfl','NaturalWitness iff whole new witness predicate by Iff.rfl','finite_8_257 discharges owner and registered prefix premises'],
          'scope':'Source-level review only. The guard itself has not been elaborated here. Kernel receipts must be obtained for the final compiled module and combined imports.'},indent=2))
if __name__=='__main__':main()
