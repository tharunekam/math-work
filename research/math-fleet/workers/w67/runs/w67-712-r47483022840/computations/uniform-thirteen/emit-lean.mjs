import {cases} from './check.mjs';
import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {dirname,join,resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
function makeModule(n,edges,goal,index,word,tape) {
  const name=`UniformArcN${n}E${edges}P${String(index).padStart(5,'0')}`;
  const rows=Array.from({length:n},()=>Array(n).fill(0));
  let p=0,card=0;
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){
    const b=word.charCodeAt(p++);if(b===48)continue;if(b!==49)throw Error('bad triple bit');
    card++;
    for(const [v,x,y] of [[i,j,k],[j,k,i],[k,i,j]]){rows[v][x]|=1<<y;rows[v][y]|=1<<x;}
  }
  if(card!==edges||p!==word.length||!tape.length)throw Error('incorrect input row');
  const matrix=rows.map(row=>'#['+row.join(',')+']').join(',\n   ');
  return {name,source:`import FleetHelpers.OppositeArcCertificate

namespace FleetHelpers.${name}
open FleetHelpers.OppositeArcCertificate

def ordinaryWord : String := "${word}"
def linkMasks : Array (Array Nat) :=
  #[${matrix}]
def conflict (i j k : Nat) : Bool :=
  (((linkMasks[i]?).getD #[])[j]?).getD 0 |>.testBit k
def tape : List Nat := [${tape.join(',')}]

def encoded : List Bool :=
  (List.range ${n}).flatMap fun i =>
    (List.range ${n}).flatMap fun j =>
      ((List.range ${n}).filter fun k => decide (i < j ∧ j < k)).map (conflict i j)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem encoded_source : encoded = ordinaryWord.toList.map (· == '1') := by decide +kernel
theorem ordinary_edges : (encoded.filter id).length = ${edges} := by decide +kernel
theorem audited : verify ${n} ${goal} conflict tape = true := by decide +kernel
theorem arc_bound (choose : Rows) (loopFree : ∀ i, choose i i = false)
    (hi : LocallyIndependent conflict choose) (ho : OppositeFree choose) :
    arcCount ${n} choose < ${goal} :=
  verify_sound ${n} ${goal} conflict tape audited choose loopFree hi ho

end FleetHelpers.${name}
`};
}

const [argEdges,argFirst,argStop,argOutput]=process.argv.slice(2);
const cohort=cases.find(x=>x[3]===Number(argEdges));if(!cohort)throw Error('choose 134, 173, or 174 ordinary edges');
const [words,n,score,edges,count]=cohort;
const first=Number(argFirst),stop=Number(argStop);
if(!argOutput||!Number.isInteger(first)||!Number.isInteger(stop)||first<0||first>=stop||stop>count)throw Error('specify [first,stop) and output directory');
const here=dirname(fileURLToPath(import.meta.url)),out=resolve(argOutput,'FleetHelpers');mkdirSync(out,{recursive:true});
const tapes=JSON.parse(readFileSync(join(here,'certificates',`n${n}-e${edges}.json`),'utf8'));
for(let i=first;i<stop;i++){
  const m=makeModule(n,edges,score-2*edges,i,words[i],tapes[i]);writeFileSync(join(out,m.name+'.lean'),m.source);
}
console.log(JSON.stringify({n,edges,target_arcs:score-2*edges,first,stop,modules:stop-first}));
