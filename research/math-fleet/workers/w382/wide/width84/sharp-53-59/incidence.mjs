import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {maskCapacities,checkMaskCapacities} from '../../../census/catalogue_search.mjs';
/** Direct four-point incidence replay, independent of the original shift-based obstruction masks. */
export function replayRegion(cuts, cap, rows, leftTarget, rightTarget, onlyGroup, start = 15) {
  const board = (1n<<90n)-1n;
  const edges = [], through = Array.from({length:90},()=>[]);
  for(let d=1;3*d<90;d++) for(let i=0;i+3*d<90;i++){
    const points=[i,i+d,i+2*d,i+3*d];
    const edge=points.reduce((mask,j)=>mask|(1n<<BigInt(j)),0n);
    edges.push(edge);
    for(const j of points) through[j].push(edge);
  }
  function propagate(pool,required,family) {
    const missing = board ^ required;
    for(const edge of family){
      const gap = edge & missing;
      if(gap===0n) return 0n;
      if((gap & (gap-1n))===0n) pool &= ~gap;
    }
    return pool;
  }
  const population = x=>{let c=0;while(x){x&=x-1n;c++;}return c;};
  const extract=(x,i,n)=>Number((x>>BigInt(i))&((1n<<BigInt(n))-1n));
  function bound(w,p,i,n) {
    const pool=extract(p,i,n), yes=extract(w,i,n);
    return Math.min(cap[pool],population(BigInt(yes))+cap[pool&~yes]);
  }
  function feasible(w,p) {
    return (w&p)===w && population(w & ((1n<<45n)-1n))<=leftTarget && population(w>>45n)<=rightTarget &&
      population(BigInt(extract(p,0,6)))+bound(w,p,6,20)+bound(w,p,26,19)>=leftTarget &&
      bound(w,p,45,20)+bound(w,p,65,19)+population(BigInt(extract(p,84,6)))>=rightTarget;
  }
  function visits(w,p,start) {
    if(!feasible(w,p)) return 1;
    let bit, j=start;
    while(j<84){
      bit=1n<<BigInt(j);
      if((p&bit)&&!(w&bit))break;
      j++;
    }
    if(j===84) throw Error('a feasible terminal board was found');
    const next=w|bit;
    return 1+visits(w,p&~bit,j+1)+visits(next,propagate(p,next,through[j]),j+1);
  }
  let leaves=0, nodes=0, prefixes=0, maxLeaf=0;
  function verifyTree(tree,w,off,start) {
    if(!Array.isArray(tree)) {
      const pool=propagate(board&~off,w,edges);
      const actual=visits(w,pool,start);
      if(actual!==tree)throw Error('incidence replay disagrees at '+w+'/'+off);
      leaves++;maxLeaf=Math.max(maxLeaf,actual);return actual;
    }
    const [j,lo,hi]=tree, bit=1n<<BigInt(j);
    if(j<start || j>=84 || ((w|off)&bit))throw Error('invalid physical split');
    return 1+verifyTree(lo,w,off|bit,j+1)+verifyTree(hi,w|bit,off,j+1);
  }
  for(const [prefix,tree] of cuts) {
    if(onlyGroup!==undefined && (prefix>>6)!==onlyGroup)continue;
    const row=rows[prefix], w=BigInt(row.required), off=BigInt(row.absent);
    const actual=verifyTree(tree,w,off,start);
    if(actual!==row.nodes)throw Error('incorrect prefix total');
    nodes+=actual;prefixes++;
  }
  return {prefixes,leaves,nodes,max_leaf:maxLeaf,progressions:edges.length};
}

const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const caps=maskCapacities(20);checkMaskCapacities(20,caps);
const report=read('numeric-receipt.json');
const manifest=read('source-manifest.json');
for(const [i,input] of manifest.inputs.entries()){
  const region=read(input.name);
  const row={required:region.req,absent:region.off,nodes:region.nodes};
  const actual=replayRegion([[0,region.tree]],caps,[row],region.l,region.r,undefined,6);
  assert.deepEqual({a:region.a,b:region.b,left:region.l,right:region.r,...actual},report.upper_frontier[i]);
}
for(const witness of report.extremizers){
  const word=BigInt(witness.word);
  const population=x=>{let k=0;while(x){x&=x-1n;k++;}return k;};
  assert.equal(population(word),40);
  const [yes,no]=report.mask.map(BigInt);
  assert.equal(word&yes,yes);assert.equal(word&no,0n);
  for(let d=1n;d*3n<90n;d++)assert.equal(word&(word>>d)&(word>>(2n*d))&(word>>(3n*d)),0n);
  assert.equal(Object.keys(witness.first_obstruction).length,50);
  for(const [index,[a,d]] of Object.entries(witness.first_obstruction)){
    const point=Number(index),after=word|(1n<<BigInt(point));
    assert.ok(!(word&(1n<<BigInt(point))) && d>0 && a>=0 && a+3*d<90);
    assert.ok([a,a+d,a+2*d,a+3*d].includes(point));
    for(let j=0;j<4;j++) assert.ok(after&(1n<<BigInt(a+d*j)));
  }
}
console.log(JSON.stringify({regions:manifest.inputs.length,extremizers:report.extremizers.length,
  visits:manifest.statistics.visits,insertions:report.single_site_insertions}));
