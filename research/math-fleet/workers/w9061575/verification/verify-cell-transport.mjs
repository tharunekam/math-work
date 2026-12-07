import {readFileSync} from "node:fs";
import * as machine from "./fused-machine-reference.mjs";

function verifyTransport(source,rows,api){
  const mod=1n<<29n, mask=(1n<<39n)-1n, tables=new Map(), ranks=new Map();
  const pattern=/private def d(\d+) \(j : ℕ\) : ℕ :=\n  \(0x([0-9a-f]+) >>> \(39\*j\)\) % 549755813888/g;
  for(const match of source.matchAll(pattern))tables.set(Number(match[1]),BigInt('0x'+match[2]));
  for(const w of rows){for(const [x,z] of [[w.p,w.n*w.i],[w.q,w.n*w.j],[w.s,w.n*w.k]]){if(ranks.has(x)&&ranks.get(x)!==z)throw Error('inconsistent rank');ranks.set(x,z)}}
  let heavy=0,total=0,max=0,implicit=0;
  for(const [x,r] of ranks){if(x<200000)continue;const bits=tables.get(x);if(bits===undefined)throw Error('missing table '+x);
    let a=0;while(api.cutoff(a+1)**2<=x)a++;
    let loss=0;
    for(let j=0;j<a;j++){const y=Math.floor(x/api.cutoff(j+1)),literal=api.terminalValue(y,j),cell=(bits>>BigInt(39*j))&mask;
      if(literal!==undefined){if(cell!==0n)throw Error('unneeded encoded cell');implicit++;loss+=literal;continue;}
      const val=Number(cell%mod), steps=Number(cell/mod), run=api.machineReference(y,j,steps);
      if(run.steps!==steps || run.word!==String(val))throw Error('bad certificate '+x+','+j);
      heavy++;total+=steps;max=Math.max(max,steps);loss+=val;
    }
    if((bits>>BigInt(39*a))!==0n)throw Error('unreachable encoded data');
    if(api.terminalValue(x,0)-loss+(a+5)-1!==r)throw Error('bad output rank '+x);
  }
  if(tables.size!==73 || heavy!==4120)throw Error('incomplete tables');
  return {large_ranks:tables.size,heavy_cells:heavy,implicit_cells:implicit,total_fused_heavy_steps:total,max_fused_steps_per_child:max,status:'PASS'};
}

const read=name=>readFileSync(new URL(name,import.meta.url),"utf8");
console.log(JSON.stringify(verifyTransport(read("../legendre/SolutionCells.lean"),JSON.parse(read("../search/witnesses.json")),machine),null,2));
