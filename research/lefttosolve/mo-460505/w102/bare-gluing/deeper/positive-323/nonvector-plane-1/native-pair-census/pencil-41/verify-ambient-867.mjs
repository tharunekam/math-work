import assert from 'node:assert/strict';
import {writeFileSync} from 'node:fs';
import {folder,inputData,read} from './inputs.mjs';
import {allTemplateTables,throughDirectionGeometry} from './verify-through-vector-spaces.mjs';

const choice=867, census=read(folder+'/through-vector-spaces.json');
const {spec,nonvector,mask}=inputData();
const G=throughDirectionGeometry(spec,nonvector), templates=allTemplateTables();
const signedLong=new Set(spec.certified_nonshort);
for(const [d,s] of G.initial)if(s){signedLong.add(d);signedLong.add(G.rep[s]);}
const bad=(d,s)=>{const i=d*G.n+s;return !!(mask[i>>3]&(1<<(i%8)));};
for(let d=1;d<G.n;d++)if(bad(d,0))signedLong.add(d);

// Reconstruct exactly the lists of legal intrinsic tables on every previously surviving space.
const designs=[];
for(const [space,want] of census.per_sum_space_multiplicities[choice]){
  const basis=[41,...G.spaces[space]],points=[];
  for(let i=0;i<27;i++){let z=0,q=i;for(const b of basis){const digit=q%3;q=Math.floor(q/3);if(digit)z=G.add(z,digit===1?b:G.neg[b]);}points.push(z);}
  const dirs=templates.dirs.map(x=>G.rep[points[x]]);
  const obligations=[];
  for(const d of dirs){if(G.initial.has(d))obligations.push([d,G.initial.get(d)]);if(G.one.has(d))obligations.push([d,G.one.get(d)]);}
  for(const l of G.localLines){const pair=G.lineId(points[l[0]],points[l[1]]);for(const entry of G.two.get(pair)||[])obligations.push(entry);}
  const start=designs.length;
  for(const [index,template] of templates.balanced.entries()){
    const sums=template.map(j=>points[j]);
    if(sums[0]!==choice||sums.some((s,j)=>bad(dirs[j],s)||(!s&&signedLong.has(dirs[j]))))continue;
    const table=new Map(dirs.map((d,j)=>[d,sums[j]]));
    if(obligations.some(([d,s])=>table.get(d)!==s))continue;
    designs.push({space,template:index,table:[...table]});
  }
  assert.equal(designs.length-start,want);
}
assert.equal(designs.length,766);
if(process.env.W102_EXPORT_867){
  const dest=process.env.W102_EXPORT_867;
  writeFileSync(dest+'/initial.txt',[...G.initial].map(p=>p.join(' ')).join('\n')+'\n');
  writeFileSync(dest+'/cases.txt',designs.map((p,i)=>[i,p.space,p.template,...p.table.flat()].join(' ')).join('\n')+'\n');
}

const receipt=read(folder+'/ambient-867.json'),seen=new Set();
let joins=0;
for(const [id,space,template,axis,third,proof] of receipt.certificates){
  assert(!seen.has(id));seen.add(id);
  const design=designs[id];assert.equal(design.space,space);assert.equal(design.template,template);
  const D=new Map([...G.initial,...design.table]),points=new Set([0,axis,third]);
  assert.equal(points.size,3);assert.equal(proof.length,25);
  for(const [x,y,z] of proof){
    assert(x!==y&&points.has(x)&&points.has(y)&&!points.has(z));
    const d=G.rep[G.sub(x,y)];assert(D.has(d));assert.equal(D.get(d),G.add(x,G.add(y,z)));
    points.add(z);joins++;
  }
  assert.equal(points.size,28);
}
assert.equal(seen.size,94);
assert.deepEqual(designs.map((_,i)=>i).filter(i=>!seen.has(i)),receipt.remaining_design_ids);
console.log(JSON.stringify({d41:choice,spaces:census.per_sum_space_multiplicities[choice].length,designs:designs.length,physical_contradictions:seen.size,checked_joins:joins,remaining:designs.length-seen.size}));
