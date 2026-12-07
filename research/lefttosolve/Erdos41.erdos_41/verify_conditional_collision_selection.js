'use strict';
const { conditionalSelection } = require('./derandomize_collision_prefixes.js');

function assert(ok, message) { if (!ok) throw new Error(message); }
function gcd(a,b) { return b === 0n ? (a < 0n ? -a : a) : gcd(b,a%b); }
function fraction(n,d) {
  const g = gcd(n,d);
  return [n/g,d/g];
}
function sum([a,b],[c,d]) { return fraction(a*d+b*c,b*d); }
function print([a,b]) { return a.toString()+'/'+b.toString(); }

function auditExpectation(instance) {
  const n=instance.n, a=BigInt(instance.numerator), q=BigInt(instance.denominator);
  const count=2**n;
  const classes=instance.checkpoints.map(c=>{
    const edges=instance.edges.filter(e=>e.every(i=>i<c.end));
    const degrees=Array.from({length:c.end},(_,i)=>edges.filter(e=>e.includes(i)).length);
    const low=edges.map(e=>e.filter(i=>degrees[i]<=c.degreeLimit));
    const projected=low.filter(e=>e.length>=2);
    return {c,projected,exceptions:low.length-projected.length};
  });
  const weights=[], values=[];
  for(let mask=0;mask<count;mask++){
    const on=i=>Boolean(mask & (1<<i));
    const k=Array.from({length:n},(_,i)=>on(i)).filter(Boolean).length;
    weights.push(a**BigInt(k)*(q-a)**BigInt(n-k));
    values.push(classes.flatMap(({c,projected})=>[
      Array.from({length:c.end},(_,i)=>on(i)).filter(Boolean).length,
      projected.filter(edge=>edge.every(on)).length]));
  }
  const total=q**BigInt(n);
  const limits=classes.flatMap(({c,exceptions})=>[c.minSelected-1,c.maxTriggered+1-exceptions]);
  let exact=[0n,1n];
  for(let j=0;j<limits.length;j++){
    const s1=values.reduce((acc,row,k)=>acc+weights[k]*BigInt(row[j]),0n);
    const s2=values.reduce((acc,row,k)=>acc+weights[k]*BigInt(row[j])**2n,0n);
    const gap=BigInt(limits[j])*total-s1;
    exact=sum(exact,fraction(s2*total-s1*s1,gap*gap));
  }
  const actual=conditionalSelection(instance);
  assert(print(exact)===actual.initialScore,'Brute expected score differs');
  return {n,assignments:count,initialScore:actual.initialScore,finalScore:actual.finalScore};
}

function example(n) {
  return {n,numerator:'1',denominator:'2',
    edges:Array.from({length:(n-2)/2},(_,i)=>[0,1,2+2*i,3+2*i]),
    checkpoints:[26,50,98].filter(k=>k<=n).map(end=>({
      end,degreeLimit:3,minSelected:Math.floor(end/3),maxTriggered:Math.floor(end/4)}))};
}

function verifyIntegerFamily(blocks) {
  const row=[0n,1n];
  for(let k=1;k<=blocks;k++) {
    const x=16n**BigInt(k);
    row.push(x,3n*x-1n);
  }
  const buckets=new Map(), supports=new Set();
  for(let i=0;i<row.length;i++)for(let j=i;j<row.length;j++)for(let k=j;k<row.length;k++){
    const s=row[i]+row[j]+row[k], triple=[i,j,k];
    const prior=buckets.get(s)||[];
    for(const a of prior){
      const delta=Array(row.length).fill(0);
      for(const t of a)delta[t]++;
      for(const t of triple)delta[t]--;
      supports.add(delta.flatMap((v,r)=>v===0?[]:[r]).join(','));
    }
    prior.push(triple);
    buckets.set(s,prior);
  }
  const expected=example(row.length).edges.map(e=>e.join(','));
  assert(supports.size===expected.length&&expected.every(e=>supports.has(e)),'Integer supports');
  return {sites:row.length,primitiveSupports:supports.size};
}

const small=[
  {n:7,numerator:'1',denominator:'2',edges:[],
   checkpoints:[{end:7,degreeLimit:2,minSelected:1,maxTriggered:0}]},
  {n:9,numerator:'2',denominator:'3',edges:[[0,1,2],[0,3,4],[0,5,6],[0,7,8],[1,3,8]],
   checkpoints:[{end:5,degreeLimit:1,minSelected:1,maxTriggered:2},
                {end:9,degreeLimit:2,minSelected:3,maxTriggered:4}]},
  {n:12,numerator:'3',denominator:'5',
   edges:[[0,2,3],[1,2,3],[0,4,5],[1,4,5],[0,6,7],[1,6,7],[0,8,9],[1,8,9],[0,10,11],[1,10,11]],
   checkpoints:[{end:12,degreeLimit:3,minSelected:3,maxTriggered:7}]}
];
const star=conditionalSelection(example(98));
const disjoint=conditionalSelection({n:24,numerator:'3',denominator:'4',
  edges:Array.from({length:8},(_,i)=>[3*i,3*i+1,3*i+2]),
  checkpoints:[{end:24,degreeLimit:2,minSelected:12,maxTriggered:7}]});
assert(star.initialCertificate && disjoint.initialCertificate,'Existence certificates');
assert(disjoint.bounds[0].active>0 && disjoint.bounds[0].retained<disjoint.bounds[0].selected,'Nonempty deletion');
console.log(JSON.stringify({brute:small.map(auditExpectation),integerFamily:verifyIntegerFamily(8),
  sharedAnchors:{initialScore:star.initialScore,finalScore:star.finalScore,bounds:star.bounds},
  disjoint:{initialScore:disjoint.initialScore,finalScore:disjoint.finalScore,bounds:disjoint.bounds}},null,2));
