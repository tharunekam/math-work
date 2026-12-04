#!/usr/bin/env python3
"""Pack a previously completed, bounded fixed-five subtree for kernel checking."""
from pathlib import Path
import hashlib,importlib.util,json,sys
sys.dont_write_bytecode=True
root=Path(__file__).resolve().parent
run=root.parents[1];out=root/'strong_staging';generator=run/'generator'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
fixture_path=generator/'sharp-packing-pilot-fixed-five.json';fixture=json.loads(fixture_path.read_text())
config=fixture['config']
if config['mode']!='five' or config['global_three_budget']!=7 or config['fermat_bases']!=[2,3,5] or config['window_multiplier']!=4:raise ValueError('Unexpected fixed fixture configuration')
paths={'driver':generator/'durable_sharp_v1.py','model':generator/'sharp_model_base.py','arith':generator/'SevenArith.snapshot.lean'}
for key,path in paths.items():
    if sha(path)!=config['source'][key]:raise ValueError('Frozen input source mismatch')
sys.path.insert(0,str(generator))
spec=importlib.util.spec_from_file_location('fixed_frozen_model',paths['driver']);model_module=importlib.util.module_from_spec(spec);spec.loader.exec_module(model_module)
model=model_module.Model('five',paths['arith'].read_text(),config['seed_modulus'],7)
spec=importlib.util.spec_from_file_location('shared_packing_codec',root/'generate_pilot.py');codec=importlib.util.module_from_spec(spec);spec.loader.exec_module(codec)

def candidates(X,N,U):
    S,Z,O,_=model.params(X);known={p for p in X if N<=p}
    return [p for p in model.range_candidates(X,O,S,N,U) if not model.skip(p,known,S,Z)]

count=0

def validate(tree,X,N):
    global count
    count+=1
    if count>64:raise ValueError('Bounded pilot node cap exceeded')
    U,V,children=tree
    if not isinstance(U,int) or U<N or V!=4*U:raise ValueError('Invalid fixed cutoff')
    primes=[p for p,_ in children]
    if primes!=sorted(set(primes)) or primes!=candidates(X,N,U):raise ValueError('Implicit fixed candidates disagree')
    for p,child in children:validate(child,[p]+X,p+1)


def encode(tree,X,N,stream):
    U,_,children=tree
    if U==N and not children:stream.append(0,1);return
    stream.append(3,2);stream.varint(U-N)
    for p,child in children:encode(child,[p]+X,p+1,stream)


def decode(buf,X,N,fuel):
    if fuel==0:return None,buf
    if buf%2==0:return [N,4*N,[]],buf//2
    rest=buf//2
    if rest%2==0:return None,rest//2
    delta,rest=codec.read_var(rest//2);U=N+delta;children=[]
    for p in candidates(X,N,U):
        child,rest=decode(rest,[p]+X,p+1,fuel-1);children.append([p,child])
    return [U,4*U,children],rest

X,N=fixture['X'],fixture['N'];validate(fixture['certificate'],X,N)
if count!=fixture['record']['subtree_nodes'] or count!=15:raise ValueError('Fixture is not the expected bounded subtree')
stream=codec.Bits();encode(fixture['certificate'],X,N,stream);packed=stream.finish()
roundtrip,rest=decode(packed,X,N,64)
if roundtrip!=fixture['certificate'] or rest!=1:raise ValueError('Independent fixed roundtrip failed')
content=f'''import SevenFixedStrongData
import SharpFixedPacking

/-! One exact, completed fixed-five subtree from the retained version-one prefix.
The original and Strong Boolean checkers independently verify the same packed
certificate. These are computational results; no full target is asserted. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
namespace SevenFixedStrongPackingPilot

def packed : Nat := {hex(packed)}
def certificate : SevenFixed.SharpCert :=
  (SevenFixed.Packing.decodePacked 5 4 64 {X} {N} packed).1

theorem consumed : (SevenFixed.Packing.decodePacked 5 4 64 {X} {N} packed).2 = 1 := by decide +kernel

theorem base_checked : SevenFixed.sharpCheck (anchor := 5) [] 64 {X} {N} certificate = true := by decide +kernel

theorem strong_checked : SevenFixedStrong.sharpCheck (anchor := 5) [] 64 {X} {N} certificate = true := by decide +kernel

end SevenFixedStrongPackingPilot
#print axioms SevenFixedStrongPackingPilot.consumed
#print axioms SevenFixedStrongPackingPilot.base_checked
#print axioms SevenFixedStrongPackingPilot.strong_checked
'''
source=out/'SevenFixedStrongPackingPilot.lean';source.write_text(content)
manifest={'fixture_sha256':sha(fixture_path),'fixture_nodes':count,'config':config,'X':X,'N':N,
          'packed_hex':hex(packed),'payload_bits_without_sentinel':stream.count,'python_roundtrip':True,
          'source_sha256':sha(source),'decoder_sha256':sha(out/'SharpFixedPacking.lean'),
          'generator_sha256':sha(Path(__file__)),'shared_codec_sha256':sha(root/'generate_pilot.py'),
          'lean_verified':False,'exact_catalog_target_proved':False}
(out/'fixed.packing.manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'nodes':count,'payload_bits':stream.count,'source_bytes':len(content.encode())},indent=2))
