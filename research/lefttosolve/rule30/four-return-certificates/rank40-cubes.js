'use strict';
const P=2**40;
const residue=n=>(n%P+P)%P;
function cubeCensus(phases) {
  const allow=new Set(phases),levels=Array.from({length:6},()=>({})),witnesses=[];
  if(phases.length!==28||phases.some(x=>allow.has(residue(x+P/2))))throw Error('rank-40 input');
  for(const root of phases){
    const steps=phases.filter(x=>x!==root).map(x=>residue(x-root)).sort((a,b)=>a-b);
    function extend(points,start,sides){
      const depth=sides.length,size=points.length;
      if(depth===5)throw Error('unexpected five-dimensional box');
      levels[depth][size]=(levels[depth][size]||0)+1;
      if(!witnesses[depth]||witnesses[depth].points.length<size)
        witnesses[depth]={root,sides,points:points.slice().sort((a,b)=>a-b)};
      for(let i=start;i<steps.length;i++){
        const shifted=points.map(x=>residue(x+steps[i]));
        if(shifted.every(x=>allow.has(x)))extend([...new Set([...points,...shifted])],i,[...sides,steps[i]]);
      }
    }
    extend([root],0,[]);
  }
  const intersectionLevels=[];
  let sets=[phases];
  while(sets.length){
    intersectionLevels.push([sets.length,Math.max(...sets.map(x=>x.length))]);
    const next=new Map;
    for(const set of sets){
      const byShift=new Map;
      for(const a of set)for(const b of set)if(a!==b){
        const d=residue(b-a);if(!byShift.has(d))byShift.set(d,[]);byShift.get(d).push(a);
      }
      for(const subs of byShift.values()){
        subs.sort((a,b)=>a-b);next.set(subs.join(','),subs);
      }
    }
    sets=[...next.values()];
  }
  intersectionLevels.push([0,0]);
  if(intersectionLevels.length!==6||!levels[4][10]||levels[4][16])throw Error('census');
  return {period:P,phases:phases.length,rooted_sorted_side_multisets_by_depth_and_vertex_count:levels,intersection_levels:intersectionLevels,largest_examples:witnesses};
}
// Returns an explicit pair of disjoint subsets with signed sum of valuation r.
function carryWitness(steps,r) {
  const bins=Array.from({length:r+1},()=>[]),weight=2**r;
  let cost=0;
  for(let i=0;i<steps.length;i++){
    let n=steps[i],v=0;
    while(v<=r && n%2===0){n/=2;v++;}
    if(v<=r){const signs=new Int8Array(steps.length);signs[i]=1;bins[v].push({n:steps[i],signs});cost+=2**v;}
  }
  if(cost<weight)return null;
  for(let v=0;v<r;v++)while(bins[v].length>=2){
    const a=bins[v].pop(),b=bins[v].pop();
    const sign=((a.n+b.n)/2**v)%4===0?-1:1;
    const n=a.n+sign*b.n;
    if(n%2**(v+1)!==0 || n%2**(v+2)===0)throw Error('carry valuation');
    const signs=Int8Array.from(a.signs,(x,i)=>x+sign*b.signs[i]);
    if(signs.some(x=>Math.abs(x)>1))throw Error('overlap');
    bins[v+1].push({n,signs});
  }
  if(!bins[r].length)throw Error('binary carry invariant');
  const w=bins[r][0],actual=steps.reduce((a,x,i)=>a+x*w.signs[i],0);
  if(actual!==w.n||actual%weight!==0||actual%(2*weight)===0)throw Error('invalid witness');
  return Array.from(w.signs);
}
function testCarries() {
  let cases=0,witnesses=0;
  for(let d=0;d<16**4;d++){
    const sides=Array.from({length:4},(_,i)=>(d>>(4*i))&15);
    const corners=[0];for(const x of sides)corners.push(...corners.map(y=>y+x));
    for(let r=0;r<4;r++){
      const cert=carryWitness(sides,r);
      if(cert){
        if(!corners.some(a=>corners.some(b=>(a-b)%2**(r+1)===2**r)))throw Error('missing pair');
        witnesses++;
      }
      cases++;
    }
  }
  return {ordered_mod16_direction_lists:16**4,valuation_tests:cases,explicit_signed_witnesses:witnesses};
}
if(typeof module!=='undefined'&&require.main===module) {
  const fs=require('node:fs'),doc=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
  console.log(JSON.stringify({cube:cubeCensus(doc.results.find(x=>x.rank===40).residues),carry:testCarries()},null,2));
}
