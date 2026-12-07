function generate(K, width=44) {
  const q=K.offsets.reduce((s,k)=>s|(1n<<BigInt(k)),0n), digit=width+4;
  const feed=[0,0,0,3,0,3,0,3,0,0,1,2,1,3,1,3,0,0,3,1,2,2,2,3,0,1,2,3].map(BigInt);
  let stride=28;
  while(K.P/stride>512) stride*=2;
  const count=K.P/stride, mask=((1n<<BigInt(width))-1n)<<2n;
  let x=(q<<2n)&mask, time=0, phase=0, data=x;
  const returns=new Map(),observations=new Map(),targets=new Map();
  for(const [a,p,d] of K.leaves) {
    returns.set(7*p,0n);
    observations.set(7*(3+a)-15,0n);
    targets.set(a+','+p,d);
  }
  const points=Array.from(new Set([...returns.keys(),...observations.keys(),...Array.from({length:count},(_,i)=>(i+1)*stride)])).sort((a,b)=>a-b);
  for(const stop of points){
    while(time<stop){phase=phase===27?0:phase+1;x=((x^((x<<1n)|(x<<2n)))&mask)|feed[phase];time++;}
    if(stop%stride===0)data|=x<<BigInt((stop/stride)*digit);
    if(returns.has(stop))returns.set(stop,x);
    if(observations.has(stop))observations.set(stop,x);
  }
  if(time!==K.P)throw Error('Tape endpoint');
  const Ether=[278,17333,9765,32125,321,17251,9814,32213,277];
  for(const [a,p,d] of K.leaves){
    const w=d+1,m=(1n<<BigInt(w+2))-1n,t=7*(3+a)-15;
    if((returns.get(7*p)&m)!==((q<<2n)&m))throw Error('Bad return '+[a,p,d]);
    let ether=Ether[1+(t-1)%8],low=0n;
    for(let i=0;i<16;i++)if(ether&(1<<(i<8?i:8+(i-8)%7)))low|=1n<<BigInt(i);
    let y=low|((((observations.get(t)&m)>>2n))<<16n),prev=0;
    for(let i=0;i<=16+d;i++){const b=Number(y&1n),ok=(t+i)%2?b:(prev|b);if(i===16+d&&ok)throw Error('Bad local window '+[a,p,d]);if((t+i)%2===0)prev=b;y=(y>>1n)^(y|(y<<1n));}
  }
  const token=K.offsets.map(i=>String(i).padStart(2,'0')).join('x'), ns='W51.Catalogue'+token,name='W51Catalogue'+token;
  const tree=(a,p,depth)=>{const d=targets.get(a+','+p);if(d!==undefined)return `tape_leaf tape sound ${K.max} ${a} ${p} ${d} (by decide) (by decide +kernel)`;
    if(p>K.P/7)throw Error('Unclosed tree');const pad='\n'+'  '.repeat(depth+2);
    return `branch (a := ${a}) (p := ${p})${pad}(${tree(a,2*p,depth+1)})${pad}(${tree(a+p,2*p,depth+1)})`;
  };
  const pre=`module

public import W51TwoSpikeCover

@[expose] public section
namespace ${ns}
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨${q}, ${stride}, ${count}, 0x${data.toString(16)}⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q ${K.max} 0 1 :=
  ${tree(0,1,0)}

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤${K.max} ∧ gstep (tr (row n ${q})) (cut n+d)=false :=
  finish (q := ${q}) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(${K.max}+1) = (${q} : Nat) % 2^(${K.max}+1)) :
    ∃ d, d≤${K.max} ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end ${ns}
`;return {name,source:pre,exports:[ns+'.deadline',ns+'.arbitrary_tail'],stride,count};
}

import { readFileSync, writeFileSync, mkdirSync } from "node:fs";
import { join } from "node:path";

const [trees, output] = process.argv.slice(2);
if (!trees || !output) throw Error("Usage: node generate.mjs trees-directory output-directory");
mkdirSync(output, {recursive:true});
for (let offset=0; offset<18; offset++) {
  const name = "offset-"+String(offset).padStart(2,"0")+".json";
  const data = JSON.parse(readFileSync(join(trees,name),"utf8"));
  for (const tree of [data.single,...data.paired]) {
    if (tree.max >= 44) continue;
    const result = generate(tree);
    writeFileSync(join(output,result.name+".lean"),result.source);
  }
}
