import assert from 'node:assert/strict';
import {frameAlgebra,centralPartitions,supportOrbits} from './projected-order-three.mjs';
import {projectedModel,bothDirections} from './all-c3-supports.mjs';
import {published,skeleton,binarySpace} from '../edge-fibres/skeleton.mjs';
import {dot,solve,complements,balancedVectors} from '../edge-fibres/binary-lifts.mjs';
function fiveSupports(orb,pent) {
 const {reps,orbits}=orb;
 const mask=row=>row.reduce((m,b)=>m|1<<b,0);
 const pop=new Uint8Array(32768);for(let i=1;i<pop.length;i++)pop[i]=pop[i>>>1]+(i&1);
 const p=pent.map(q=>mask(q.e)),target=reps.map(([a,b])=>4-pent.filter(q=>q.e.includes(a)&&q.e.includes(b)).length);
 const code=target.reduce((w,n,i)=>w+(BigInt(n)<<BigInt(5*i)),0n);
 const rows=orbits.map(o=>({...o,code:BigInt(o.code),ms:o.rows.map(mask)})).filter(o=>o.rows.length===5&&o.freq.every((x,i)=>x<=target[i])&&o.ms.every((a,i)=>p.every(b=>pop[a&b]<=4)&&o.ms.slice(0,i).every(b=>pop[a&b]<=4)));
 const half=new Map(),good=[],conflict=(a,b)=>a.ms.some(x=>b.ms.some(y=>pop[x&y]>4));let pairCount=0,joins=0;
 for(let i=0;i<rows.length;i++){const a=rows[i];for(let j=0;j<i;j++){const b=rows[j];if(a.freq.some((v,k)=>v+b.freq[k]>target[k])||conflict(a,b)) continue;
  const s=a.code+b.code,pair=[j,i];if(!half.has(s))half.set(s,[]);half.get(s).push(pair);pairCount++;
 }}
 for(const [s,A] of half){const B=half.get(code-s);if(!B)continue;for(const [i,j] of A)for(const [k,l] of B){if(j>=k)continue;joins++;
 const I=[i,j,k,l],R=I.map(x=>rows[x]);if(R.some((o,n)=>R.slice(0,n).some(v=>conflict(o,v))))continue;good.push(R.flatMap(q=>q.rows));
 }}
 return {good,pairs:pairCount,candidates:rows.length,joins};
}

function balancedWordSearch(forms,dimension) {
  const full = 1n << BigInt(dimension), imposed = [], words = [];
  let nodes = 0;
  function visit(constraints) {
    nodes++;
    const keep = [], scores = new Map();
    let forced = null;
    for (const [a,b] of constraints) {
      if (a === 1n || b === 1n || (a ^ b) === 1n) continue;
      if (!a && !b) return;
      if (!a || !b || a === b) forced = a || b;
      else for (const form of [a,b,a^b]) {
        const key = form & ~1n;
        scores.set(key, 1+(scores.get(key)||0));
      }
      keep.push([a,b]);
    }
    if (!keep.length) {
      const system = solve(imposed,dimension);
      if (!system) throw Error('inconsistent reduced equations');
      const points = [system.particular];
      for (const h of system.basis) points.push(...points.map(x=>x^h));
      words.push(...points);
      return;
    }
    let form=forced,max=0;
    if (form===null) for (const [h,n] of scores) if(n>max){max=n;form=h;}
    const pivot=1n<<BigInt(form.toString(2).length-1);
    for (const value of forced===null?[1n,0n]:[1n]) {
      const rhs=(form&1n)^value, equation=(form>>1n)|(rhs?full:0n), sub=a=>(a&pivot)?a^form^value:a;
      imposed.push(equation);
      visit(keep.map(([a,b])=>[sub(a),sub(b)]));
      imposed.pop();
    }
  }
  visit(forms.map(([a,b])=>[a<<1n,b<<1n]));
  return {nodes,words};
}

const verts=[0,1,2,3,4,5], perm=a=>a.length?a.flatMap(x=>perm(a.filter(y=>x!==y)).map(u=>[x,...u])):[[]];
const S=perm(verts), algebra=frameAlgebra(S);
const H=algebra.group([algebra.index.get('123405')]);
const {rows,edges,count}=centralPartitions(S,H), orbit=supportOrbits(edges,H,S);
assert.deepEqual([count,rows.length,orbit.orbits.length,orbit.reps.length],[126,12,1001,21]);
const models=new Map, pencilCounts=[];
for(const pent of rows){
 const out=fiveSupports(orbit,pent);pencilCounts.push(out.good.length);
 for(const six of out.good){
   const m=projectedModel(edges,pent.concat(six.map(e=>({f:-1,e}))),S);
   models.set(m.canonical,m);
 }
}
assert.deepEqual(pencilCounts,[8,8,0,0,0,8,8,0,0,0,0,0]);
assert.equal(models.size,8);
const classes=[];
for(const m of models.values()){
 const s=binarySpace(m),dual=bothDirections(s), w=balancedWordSearch(dual.forms,dual.d);
 assert(w.words.every(x=>dual.forms.every(([a,b])=>dot(a,x)||dot(b,x))));
 for(const x of w.words)assert.equal(complements(dual,x),null);
 if(w.words.length){
  const independent=balancedVectors(dual.forms,Array.from({length:dual.d},(_,i)=>1n<<BigInt(i)));
  assert.deepEqual(independent.vectors,w.words);
 }
 classes.push({projectionGroup:m.perms.length,gaugeDimension:s.d,reciprocalDimension:dual.d,
              binaryWords:w.words.map(String),searchNodes:w.nodes});
}
assert.deepEqual(classes.map(q=>q.binaryWords.length),[1,0,0,0,0,0,0,0]);
const source=binarySpace(skeleton(published().blocks)), q=source.rows.filter(r=>r.f>=0).map(t=>({f:t.f-60,e:t.edges}));
const hg=source.perms.find(h=>h.v.filter((v,i)=>v===i).length===1&&h.v.every((v,i)=>h.v[h.v[h.v[h.v[v]]]]===i));
assert(hg);
const group=algebra.group([algebra.index.get(hg.v.join(''))]);assert.equal(group.length,5);
const control=fiveSupports(supportOrbits(edges,group,S),q),key=r=>r.map(e=>e.slice().sort((a,b)=>a-b).join(',')).sort().join(';');
assert(control.good.some(v=>key(v)===key(source.rows.filter(r=>r.f<0).map(r=>r.edges))));
const dual=bothDirections(source),x=0x59ef09b65ad36452n,y=0x36b65ba5b6d417e6bn;
assert(dual.forms.every(([a,b])=>((dot(a,x)&dot(b,y))^(dot(a,y)&dot(b,x)))===1));
console.log(JSON.stringify({pencils:count,eligible:rows.length,pencilCounts,classes,controlCompletions:control.good.length}));
