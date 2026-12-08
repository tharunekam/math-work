'use strict';
// Verify the colored Paley graph's geometric automorphisms and rotation lifts.
const reduction = require('./explicit-degree16-receipt.json').reductions.nonsplit_degree_one_places.find(v => v.p === 139);
const galois = require('./dihedral-field.json');
const mod = x => (x % 17 + 17) % 17;
const squares = new Set([1,2,4,8,9,13,15,16]);
const edge = (i,j) => squares.has(mod(j-i));
const pair = i => Math.min(mod(i),mod(-i));
const coordinates = Array.from({length:9},(_,i)=>reduction.diagonal[i]);
if(new Set(coordinates).size!==9)throw Error('diagonal labels coincide after reduction');
for(let i=0;i<17;i++)if(reduction.diagonal[i]!==coordinates[pair(i)])throw Error('unexpected reflection fiber');
function preserves(perm){for(let i=0;i<17;i++)for(let j=0;j<17;j++)if(edge(perm(i),perm(j))!==edge(i,j))return false;return true;}
const masks=[];
for(let mask=0;mask<256;mask++){
  const perm=i=>i===0?0:(mask&(1<<(pair(i)-1)))?mod(-i):i;
  if(preserves(perm))masks.push(mask);
}
if(masks.join()!=='0,255')throw Error('additional graph automorphism');
function order(x){let p=1;for(let j=1;j<=16;j++){p=mod(p*x);if(p===1)return j;}throw Error('nonunit');}
const lifts=[];
for(let j=0;j<4;j++){
  const target=pair(2**j),m=[...squares].filter(a=>pair(a)===target).sort((a,b)=>a-b);
  if(m.length!==2||m.some(a=>!preserves(i=>mod(a*i))))throw Error('bad multiplier lift');
  const q=[1,4,2,4][j],ord=m.map(order);
  if(j && ord.some(t=>t!==2*q))throw Error('wrong lift order');
  lifts.push({quartic_shift:j,label_degree:q,multipliers:m,vertex_orders:ord});
}
const stabilizer=galois.actions_on_t_u_tu.map((s,i)=>s[0]===1&&s[1]===1?i:null).filter(i=>i!==null);
if(stabilizer.length!==4||!stabilizer.some(i=>galois.orders[i]===4))throw Error('wrong field-of-moduli subgroup');
const result={field_of_definition_degree:16,field_of_moduli_degree:4,coordinates_mod_139:coordinates,automorphism_masks:masks,quartic_stabilizer:stabilizer,minimal_lift_orders:lifts};
console.log(JSON.stringify(result,null,2));
