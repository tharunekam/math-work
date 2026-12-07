'use strict';
// Verify the primitive-support encoding and the finite alteration identities.
function assert(ok,msg) { if(!ok)throw Error(msg); }
function pop(x) { let n=0;while(x){x&=x-1;n++;}return n; }
function maxBit(x) { return 1<<(31-Math.clz32(x)); }
function tuples(row,k) {
  const bySum=new Map();
  function visit(start,left,sum,counts) {
    if(left===0){
      if(!bySum.has(sum))bySum.set(sum,[]);
      bySum.get(sum).push([...counts]);
      return;
    }
    for(let i=start;i<row.length;i++){
      counts[i]++;visit(i,left-1,sum+row[i],counts);counts[i]--;
    }
  }
  visit(0,k,0,Array(row.length).fill(0));
  return bySum;
}
function supports(row,properOnly) {
  const edges=new Set();
  for(const size of properOnly?[1,2,3]:[3]){
    for(const family of tuples(row,size).values()){
      for(let i=0;i<family.length;i++)for(let j=0;j<i;j++){
        let mask=0,shared=false;
        for(let t=0;t<row.length;t++){
          if(family[i][t] && family[j][t])shared=true;
          if(family[i][t]!==family[j][t])mask|=1<<t;
        }
        if(!properOnly || !shared)edges.add(mask);
      }
    }
  }
  return [...edges].sort((a,b)=>a-b);
}
function b3(row,selected) {
  const a=row.filter((_,i)=>selected&(1<<i)), seen=new Set();
  for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)for(let k=j;k<a.length;k++){
    const sum=a[i]+a[j]+a[k];if(seen.has(sum))return false;seen.add(sum);
  }
  return true;
}
function prune(edges,selected) {
  let killed=0;
  for(const e of edges)if((e&selected)===e)killed|=maxBit(e);
  return selected&~killed;
}
function auditPadding(row, energy, trivial) {
  const pairs=tuples(row,2);
  const n=row.length;
  let energy2=0, p3=0, p4=0, g3=0;
  for(const [sum,family] of pairs){
    const ways=family.reduce((acc,f)=>acc+(f.includes(2)?1:2),0);
    energy2+=ways**2;
    if(row.some(a=>2*a===sum))g3+=ways;
    for(let i=0;i<family.length;i++)for(let j=0;j<i;j++){
      if(family[i].includes(2)||family[j].includes(2))p3++;else p4++;
    }
  }
  let proper3=0;
  for(const family of tuples(row,3).values()){
    const ways=family.map(f=>f.includes(3)?1:f.includes(2)?3:6);
    for(let i=0;i<family.length;i++)for(let j=0;j<i;j++){
      if(family[i].every((m,k)=>m===0||family[j][k]===0))proper3+=2*ways[i]*ways[j];
    }
  }
  const pairExcess=energy2-(2*n*n-n);
  assert(pairExcess===8*p4+4*p3 && g3===n+2*p3,'fourth moment and progressions');
  assert(energy-trivial-proper3===72*(n-2)*p4+(36*n-60)*p3,'ordered padding multiplicities');
  assert(proper3===energy-trivial-9*(n-2)*pairExcess-6*(g3-n),'corrected sixth moment');
  const corrected=pairExcess+proper3, supportCount=supports(row,true).length;
  assert(2*supportCount<=corrected && corrected<=36*6**6*supportCount,'pointwise proper moment');
  return {p3,p4,proper3,corrected};
}
function auditEnergy(row) {
  const histogram=new Map();
  for(const a of row)for(const b of row)for(const c of row){
    const s=a+b+c;
    histogram.set(s,(histogram.get(s)||0)+1);
  }
  let energy=0;
  for(const count of histogram.values())energy+=count*count;
  const n=row.length;
  const trivial=6*n**3-9*n**2+4*n;
  let trivialDirect=0;
  for(const family of tuples(row,3).values())for(const counts of family){
    const permutations=counts.includes(3)?1:counts.includes(2)?3:6;
    trivialDirect+=permutations**2;
  }
  assert(trivial===trivialDirect,'trivial ordered presentations');
  const count=supports(row,true).length;
  const excess=energy-trivial;
  assert(excess>=2*count,'two orientations for every support');
  const sidon=[...tuples(row,2).values()].every(f=>f.length===1);
  if(sidon)assert(excess<=36*6**6*count,'Sidon presentations per support');
  assert((excess===0)===b3(row,(1<<n)-1),'zero excess and B3');
  return {energy,trivial,excess,sidon,...auditPadding(row,energy,trivial)};
}
function auditRow(row) {
  const edges=supports(row,false),direct=supports(row,true);
  assert(String(edges)===String(direct),'cancelled and disjoint supports');
  let prefixes=0;
  for(let chosen=0;chosen<1<<row.length;chosen++){
    const independent=edges.every(e=>(e&chosen)!==e);
    assert(independent===b3(row,chosen),'repetitions or padding');
    const kept=prune(edges,chosen);assert(b3(row,kept),'pruning safety');
    for(let n=0;n<=row.length;n++){
      const prefix=(1<<n)-1;
      assert((kept&prefix)===prune(edges,chosen&prefix),'prefix locality');
      prefixes++;
    }
  }
  const moments=Array.from({length:row.length+1},(_,i)=>auditEnergy(row.slice(0,i)));
  return {moment:moments.at(-1),momentPrefixes:moments.length,sites:row.length,supports:edges.length,selections:1<<row.length,prefixComparisons:prefixes};
}
function auditVariance() {
  const bits=(...v)=>v.reduce((s,i)=>s|(1<<i),0);
  const n=12,edges=[bits(0,1,2),bits(0,1,3)];
  for(let i=0;i<10;i++)for(const high of [0,1])edges.push(bits(high,2+i,2+(i+1)%10));
  const degree=Array.from({length:n},(_,i)=>edges.filter(e=>e&(1<<i)).length);
  const high=degree.reduce((s,v,i)=>v>5?s|(1<<i):s,0);
  const fibres=edges.map(e=>e&~high).filter(e=>pop(e)>=2);
  const outcomes=1<<n;
  let sum=0,squares=0;
  for(let mask=0;mask<outcomes;mask++){
    const y=fibres.filter(e=>(mask&e)===e).length;
    sum+=y;squares+=y*y;
    const triggered=edges.filter(e=>(mask&e)===e).length;
    assert(triggered<=y+edges.length-fibres.length,'exception allowance');
  }
  const orderedPairs=fibres.reduce((s,e)=>s+fibres.filter(f=>e&f).length,0);
  assert(4*sum<=outcomes*edges.length,'mean upper bound at p=1/2');
  assert(squares*outcomes-sum*sum<=orderedPairs*outcomes*outcomes,'covariance upper bound');
  assert(orderedPairs<=3*5*edges.length,'low degree incidence bound');
  return {outcomes,edges:edges.length,highSites:pop(high),exceptional:edges.length-fibres.length,
          projectedIndicators:fibres.length,distinctProjections:new Set(fibres).size,
          expectation:sum/outcomes,variance:squares/outcomes-(sum/outcomes)**2,orderedPairs};
}
const rows=[[0,1,2,3,4,5,6,7,8,9,10],[0,1,3,9,27,38],[1,4,11,19,24,36,41,50]];
const smallInterval=Array.from({length:10},(_,i)=>i);
const paddingRows=1<<smallInterval.length;
for(let mask=0;mask<paddingRows;mask++)auditEnergy(smallInterval.filter((_,i)=>mask&(1<<i)));
console.log(JSON.stringify({paddingRows,rows:rows.map(auditRow),variance:auditVariance()},null,2));
