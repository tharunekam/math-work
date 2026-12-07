import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

import {pathToFileURL} from 'node:url';

export function physicalIncidence(raw) {
  const pairs = raw.trim().split('\n').map(line=>line.split(/\s+/).slice(0,2).map(BigInt));
  const cols = [];
  for(let d=1;3*d<90;d++)for(let a=0;a+3*d<90;a++)if(a+d<45&&45<=a+2*d)
    cols.push([(1n<<BigInt(a))|(1n<<BigInt(a+d)),(1n<<BigInt(89-a-2*d))|(1n<<BigInt(89-a-3*d))]);
  if(cols.length!==337 || pairs.length!==4433) {
    throw Error('invalid matrix size or index');
  }
  return pairs.map(([l,r])=>cols.flatMap(([a,b],c)=>(l&a)===a&&(r&b)===b?[c]:[]));
}

export function verifyWithIncidence(incidence, proof) {
  const fixed = new Set(proof.fixed_columns_present);
  if([...fixed].some(c=>!Number.isInteger(c)||c<0||c>=337))throw Error('fixed index');
  const target = proof.minimum_additional_columns, seen = new Set();
  if(fixed.size!==proof.fixed_columns_present.length || proof.target_total!==fixed.size+target) {
    throw Error('invalid declared bound');
  }
  let leaves=0, least=null;
  function walk(path) {
    const key = path.map(([c,v])=>c+':'+v).join(','), node=proof.tree[key];
    if(!node||seen.has(key))throw Error('tree structure');
    seen.add(key);
    const pinned = new Map(path);
    if(Object.hasOwn(node,'split')) {
      const c=node.split;
      if(!Number.isInteger(c)||c<0||c>=337||pinned.has(c)||fixed.has(c))throw Error('split');
      walk([...path,[c,0]]);walk([...path,[c,1]]);return;
    }
    const loads = new Array(337).fill(0n), rows=new Set(); let gain=0n;
    for(const [r,v] of node.weight) {
      if(!Number.isInteger(r)||r<0||r>=4433||rows.has(r)||!Number.isSafeInteger(v)||v<=0)throw Error('weight');
      if(incidence[r].some(c=>fixed.has(c)))throw Error('the fixed core already hits a weighted row');
      rows.add(r); gain+=BigInt(v); for(const c of incidence[r])loads[c]+=BigInt(v);
    }
    let cap=0n, chosen=0;
    for(let c=0;c<337;c++) {
      if(pinned.get(c)===1){chosen++;gain-=loads[c];}
      else if(!pinned.has(c)&&!fixed.has(c)&&loads[c]>cap)cap=loads[c];
    }
    const slack=gain-BigInt(target-1-chosen)*cap;
    if(slack<=0n||gain!==BigInt(node.reward)||cap!==BigInt(node.capacity)||chosen!==node.fixed)
      throw Error('weighted incidence inequality');
    leaves++; if(least===null||slack<least)least=slack;
  }
  walk([]);
  if(seen.size!==Object.keys(proof.tree).length)throw Error('unreachable node');
  return {fixed:fixed.size,minimum_additional:target,minimum_total:fixed.size+target,
    conditional_on_all_fixed_columns:true,nodes:seen.size,leaves,least_integer_excess:String(least)};
}

if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  const raw=readFileSync(process.argv[2]), proof=JSON.parse(readFileSync(process.argv[3],'utf8'));
  if(createHash('sha256').update(raw).digest('hex')!==proof.physical_data_sha256)throw Error('domain digest');
  console.log(JSON.stringify(verifyWithIncidence(physicalIncidence(raw.toString('utf8')),proof)));
}
