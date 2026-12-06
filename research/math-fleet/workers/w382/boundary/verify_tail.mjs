import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { fileURLToPath } from 'node:url';
import { popcount } from './prefix_maxima.mjs';
function lateRows() {
  const catalogue=[];
  for(let d=1;3*d<90;d++)for(let a=0;a+3*d<90;a++){
    if(a+3*d<67)continue;
    let lo=0,hi=0,q=0,r=0;
    for(const p of [a,a+d,a+2*d,a+3*d])if(p<32)lo|=1<<p;
      else if(p<45)hi|=1<<(p-32);else if(p<67)q|=1<<(p-45);else r|=1<<(p-67);
    catalogue.push({a,d,lo,hi,q,r});
  }
  return catalogue;
}
function tailProof(left,q,root,need,rows) {
  const lo=left|0,hi=Math.floor(left/2**32);
  const applicable=new Map();
  for(let index=0;index<rows.length;index++){
    const e=rows[index];
    if((lo&e.lo)===e.lo&&(hi&e.hi)===e.hi&&(q&e.q)===e.q&&(root&e.r)===e.r&&!applicable.has(e.r))applicable.set(e.r,index);
  }
  const active=Array.from(applicable,([mask,id])=>({mask,id,degree:0,size:popcount(mask)}));
  const occurrence=new Uint16Array(23);
  for(const e of active)for(let x=e.mask;x;x&=x-1)occurrence[31-Math.clz32(x&-x)]++;
  for(const e of active)for(let x=e.mask;x;x&=x-1)e.degree+=occurrence[31-Math.clz32(x&-x)];
  active.sort((a,b)=>a.size-b.size||a.degree-b.degree||a.id-b.id);
  const table=new Map(), nodes=[];
  function visit(mask){
    if(table.has(mask))return table.get(mask);
    let upper=popcount(mask), used=0,pack=[];
    const eligible=active.filter(e=>(mask&e.mask)===e.mask);
    for(const e of eligible){
      if(upper<need)break;
      if(used&e.mask)continue;
      used|=e.mask;upper--;pack.push(e.id);
    }
    let proof;
    if(upper<need)proof=[mask,0,...pack];
    else {
      if(!eligible.length)throw Error('compatible true tail '+left+' '+q+' '+mask);
      const e=eligible[0];
      const children=[];
      for(let x=e.mask;x;x&=x-1)children.push(visit(mask^(x&-x)));
      proof=[mask,1,e.id,...children];
    }
    let id=nodes.length;nodes.push(proof);table.set(mask,id);return id;
  }
  const result=visit(root);
  if(result!==nodes.length-1)throw Error('unexpected root');
  return nodes;
}
function validateTail(left,q,availability,needed,nodes,rows) {
  const prefix=BigInt(left)|(BigInt(q)<<45n), lateFull=2**23-1;
  function geometric(id) {
    const {a,d}=rows[id];if(!(d>0&&a>=0&&a+3*d<90))throw Error('outside');
    let e=0;
    for(const p of [a,a+d,a+2*d,a+3*d]){
      if(p<67){if(!(prefix&(1n<<BigInt(p))))throw Error('required past bit absent');}
      else e|=1<<(p-67);
    }
    if(!e)throw Error('empty tail row');return e;
  }
  for(let i=0;i<nodes.length;i++){
    const [m,tag,...proof]=nodes[i];
    if((m&availability)!==m||m<0||m>lateFull)throw Error('impossible upper mask');
    if(tag===0){
      let used=0;
      for(const id of proof){const e=geometric(id);if((e&m)!==e||(e&used))throw Error('packing overlap');used|=e;}
      if(popcount(m)-proof.length>=needed)throw Error('weak packing');
    }else if(tag===1){
      const [id,...prior]=proof, e=geometric(id);
      if((e&m)!==e||prior.length!==popcount(e))throw Error('split shape');
      let j=0;for(let x=e;x;x&=x-1){const c=prior[j++];if(!Number.isInteger(c)||c<0||c>=i||nodes[c][0]!==m-(x&-x))throw Error('bad child');}
    }else throw Error('invalid tag');
  }
  if(nodes.at(-1)[0]!==availability)throw Error('wrong physical root');
}
export { lateRows, tailProof, validateTail };

export function verifyForest(records) {
  const rows = lateRows(), digest = createHash('sha256'), field = Buffer.alloc(8);
  const stats = {cases: 0, nodes: 0, leaves: 0, branches: 0, largest: 0, packing_rows: 0};
  function add(n) {
    assert(Number.isSafeInteger(n) && n >= 0);
    field.writeBigUInt64LE(BigInt(n)); digest.update(field);
  }
  for (const [left, early, available, need, nodes] of records) {
    validateTail(left, early, available, need, nodes, rows);
    for (const n of [left, early, available, need, nodes.length]) add(n);
    stats.cases++; stats.nodes += nodes.length;
    stats.largest = Math.max(stats.largest, nodes.length);
    for (const node of nodes) {
      add(node.length);
      for (const n of node) add(n);
      if (node[1] === 0) { stats.leaves++; stats.packing_rows += node.length - 2; }
      else stats.branches++;
    }
  }
  return {...stats, certificate_sha256: digest.digest('hex')};
}

export function readForest() {
  const lines = readFileSync(new URL('tail22-19.jsonl', import.meta.url), 'utf8').trimEnd().split('\n');
  return lines.map(line => JSON.parse(line));
}
if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const expected = JSON.parse(readFileSync(new URL('raw22-19.json', import.meta.url)));
  const actual = verifyForest(readForest());
  assert.deepEqual(actual, expected.forest);
  console.log(JSON.stringify(actual));
}
