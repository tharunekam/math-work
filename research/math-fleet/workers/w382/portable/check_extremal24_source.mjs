/** Replay the exact self-contained Lean program directly on the 45- and 90-site boards. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';

function validMasks(width, size) {
  const masks = [];
  function visit(word, start, remaining) {
    if (remaining === 0) {
      for (let d = 1; 3 * d < width; d++) {
        if (word & (word >>> d) & (word >>> (2*d)) & (word >>> (3*d))) return;
      }
      masks.push(word);
      return;
    }
    for (let i = start; i <= width - remaining; i++) {
      visit(word | (1 << i), i + 1, remaining - 1);
    }
  }
  visit(0, 0, size);
  return masks;
}


function physicalMask(w, p) {
  let part=0;
  for(let j=p;j<45;j+=2)if(Math.floor(w/(2**j))%2)part+=2**Math.floor(j/2);
  return part;
}

function checkPhysicalProgram(width, fixed, program, moving, target, expected) {
  const bound=(1n<<BigInt(width))-1n;
  const groups=[];
  let code=BigInt('0x'+program);
  while(code){
    const op=Number(code&8191n);
    code>>=13n;
    if(op>=4096){groups.push([op-4096]);continue;}
    const a=Math.floor(op/32),d=op%32;
    if(!d||a+3*d>=width)throw Error('invalid progression');
    const g=[a,a+d,a+2*d,a+3*d].filter(x=>!(fixed&(1n<<BigInt(x))));
    if(g.length!==2)throw Error('invalid pair projection');
    groups.push(g);
  }
  if(JSON.stringify(groups.flat().sort((a,b)=>a-b))!==JSON.stringify(moving))throw Error('bad partition');
  if(fixed&~bound)throw Error('range');
  let nodes=0,tests=0;const out=[];
  function safe(w){
    tests++;
    for(let d=1n;3n*d<BigInt(width);d++)if(w&(w>>d)&(w>>(2n*d))&(w>>(3n*d)))return false;
    return true;
  }
  function visit(group,need,prior) {
    nodes++;
    if(!need){out.push(prior.toString());return;}
    if(groups.length-group<need)return;
    if(groups.length-group>need)visit(group+1,need,prior);
    for(const j of groups[group]) {
      const w=prior|(1n<<BigInt(j));
      if(safe(w))visit(group+1,need-1,w);
    }
  }
  visit(0,target,fixed);
  if(JSON.stringify(out.sort())!==JSON.stringify(expected.map(String).sort()))throw Error('incorrect terminal states '+out);
  return {nodes,tests};
}

const source = readFileSync(new URL('proofs/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R1.H1.R3.H2.R1.H1.R1.H3.R1.H3.lean', import.meta.url), 'utf8');
const extremes = [31804531573431,32608170874599];
const classes = [['even13',0,13,11],['even14',0,14,10],['odd13',1,13,11],['odd12',1,12,12]];
let nodes=0, tests=0, profiles=0;
for (const [name,p,k,target] of classes) {
  const pattern=new RegExp('private def '+name+'Part[0-9]+ : List Profile := \\[\\n([\\s\\S]*?)\\]\\n\\n','g');
  const rows=[...source.matchAll(pattern)].flatMap(block=>
    [...block[1].matchAll(/⟨(\d+), 0x([\da-f]+)⟩/g)].map(m=>[Number(m[1]),m[2]]));
  assert.deepEqual(rows.map(r=>r[0]),validMasks(23-p,k).sort((a,b)=>a-b));
  const moving=Array.from({length:45},(_,i)=>i).filter(j=>j%2!==p);
  for(const [w,program] of rows){
    let fixed=0n;
    for(let j=p;j<45;j+=2)if(w&(1<<Math.floor(j/2)))fixed|=1n<<BigInt(j);
    const survivors=extremes.filter(x=>physicalMask(x,p)===w);
    const d=checkPhysicalProgram(45,fixed,program,moving,target,survivors);
    nodes+=d.nodes; tests+=d.tests; profiles++;
  }
}
assert.deepEqual([profiles,nodes,tests],[5661,142555,278599]);
const rights=[...source.matchAll(/private def rightPlan[12] : Nat := 0x([\da-f]+)/g)].map(m=>m[1]);
assert.equal(rights.length,2);
const moving=Array.from({length:45},(_,j)=>45+j);
const after=rights.map((bank,i)=>checkPhysicalProgram(90,BigInt(extremes[i]),bank,moving,17,[]));
assert.deepEqual(after,[{nodes:13407,tests:13970},{nodes:4187,tests:4187}]);
console.log(JSON.stringify({profiles,physical_45_nodes:nodes,physical_45_insertions:tests,right:after}));
