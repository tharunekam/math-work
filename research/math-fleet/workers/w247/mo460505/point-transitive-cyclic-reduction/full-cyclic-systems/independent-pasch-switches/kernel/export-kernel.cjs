#!/usr/bin/env node
'use strict';
const fs=require('node:fs');
const model=require('../../systems.json')[1], trace=require('../common-generation.json'), switches=[[0,4,89,108,107,102],[89,69,80,4,0,14],[4,38,50,89,0,110]];
const id=Array.from({length:133},(_,i)=>i), all=[], owners=new Int16Array(133).fill(-1);
function line(t,row){for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)t[row[i]][row[j]]=row[3-i-j];}
for(const ext of model.extensions){
  const base=id.map(x=>id.map(y=>x===y?x:-1));
  for(const r of model.commonGenerators.concat(ext))for(const h of id)line(base,r.map(x=>(x+h)%133));
  for(let opt=0;opt<4;opt++){
    const t=base.map(r=>r.slice());
    for(let h=0;h<133;h++)for(const [j,z]of switches.entries()){
      const [a,b,c,d,e,f]=z.map(x=>(x+h)%133),old=[[a,b,c],[a,d,e],[f,b,d],[f,c,e]];
      for(const r of old){if(base[r[0]][r[1]]!==r[2])throw Error('old line');if(r.includes(0))for(const y of r)if(y!==0){if(owners[y]!==-1&&owners[y]!==h)throw Error('ownership');owners[y]=h;}}
      if(opt===j+1)for(const rr of[[a,b,d],[a,c,e],[f,b,c],[f,d,e]])line(t,rr);
    }
    for(const x of id)for(const y of id)if(t[x][y]!==(x+t[0][(y+133-x)%133])%133)throw Error('covariance');
    all.push(t[0]);
  }
}
let source=`prelude
import Init.Data.Array.Basic
import Init.Data.Nat.Div.Basic
import Init.Data.List.Lemmas
import Init.Tactics
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

namespace W247.IndependentSwitches

inductive State where
  | zero | one | two | three

def stateIndex : State → Nat
  | .zero => 0
  | .one => 1
  | .two => 2
  | .three => 3

def zeroTables : Array (Array Nat) := #[`+all.map(r=>'#['+r.join(',')+']').join(',\n')+']\n\n';
source+='def owners : Array Nat := #['+Array.from(owners,x=>x<0?0:x).join(',')+']\n\n';
source+=`def uniformProduct (base localState : State) (x y : Nat) : Nat :=
  (x + (zeroTables[4 * stateIndex base + stateIndex localState]!)[(y+133-x)%133]!) % 133

def product (base : State) (selection : Nat → State) (x y : Nat) : Nat :=
  uniformProduct base (selection ((x + owners[(y+133-x)%133]!)%133)) x y

def Covers (P : Nat → Prop) : List Nat → Prop
  | [] => True
  | x :: xs => P x ∧ Covers P xs

`;
const S=new Set(trace.start),steps=trace.deriv;
for(const [i,[x,y,z]] of steps.entries()){
 if(!S.has(x)||!S.has(y)||S.has(z)||all.some(r=>(x+r[(y+133-x)%133])%133!==z))throw Error('invalid trace');
 S.add(z);
 source+='theorem fixed'+i+' (base localState : State) : uniformProduct base localState '+x+' '+y+' = '+z+' := by\n';
 source+='  cases base <;> cases localState <;> decide +kernel\n\n';
}
if(S.size!==133||id.some(x=>!S.has(x)))throw Error('incomplete trace');
source+=`theorem everySwitchStringGeneratesAll
    (base : State) (selection : Nat → State) (P : Nat → Prop)
    (closed : ∀ x y, P x → P y → P (product base selection x y))
    (p0 : P 0) (p1 : P 1) (p8 : P 8) : Covers P (List.range 133) := by
`;
for(const [i,[x,y,z]] of steps.entries()){
 source+='  have p'+z+' : P '+z+' := by\n    simpa only [product, fixed'+i+'] using closed '+x+' '+y+' p'+x+' p'+y+'\n';
}
source+='  change '+id.map(x=>'P '+x+' ∧ ').join('')+'True\n';
source+='  exact ⟨'+id.map(x=>'p'+x).join(',')+', True.intro⟩\n\n#print axioms everySwitchStringGeneratesAll\nend W247.IndependentSwitches\n';
fs.writeFileSync(process.argv[2],source);
