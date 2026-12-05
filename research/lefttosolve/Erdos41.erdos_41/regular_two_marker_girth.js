"use strict";

function graph(q) {
  const size=q**3, left=Array.from({length:size},()=>[]),right=Array.from({length:size},()=>[]);
  const key=(x,y,z)=>(x*q+y)*q+z, mod=x=>(x%q+q)%q;
  for(let x=0;x<q;x++)for(let y=0;y<q;y++)for(let z=0;z<q;z++){
    const i=key(x,y,z);
    for(let a=0;a<q;a++) {
      const j=key(a,mod(a*x-y),mod(a*x*x-z));left[i].push(j);right[j].push(i);
    }
  }
  let total=0,maxPaths=0,pathsToAdjacent=0;
  for(let i=0;i<size;i++) {
    const ends=new Uint8Array(size), neighbors=new Set(left[i]);
    for(const j of left[i]) for(const k of right[j]) if (k!==i)
      for(const l of left[k]) if (l!==j) {
        ends[l]++;total++;maxPaths=Math.max(maxPaths,ends[l]);
        if(neighbors.has(l)) pathsToAdjacent++;
      }
  }
  if(maxPaths>1||pathsToAdjacent!==0||total!==q**4*(q-1)**2) throw Error("girth failure");
  return {q,vertices_per_side:size,edges:q**4,length_three_paths:total,
          maximum_paths_per_endpoint_pair:maxPaths,paths_whose_endpoints_are_adjacent:pathsToAdjacent};
}
function trueB3(a) {
  const triples=new Set();
  for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)for(let k=j;k<a.length;k++) {
    const t=a[i]+a[j]+a[k];if(triples.has(t))return false;triples.add(t);
  }
  return true;
}
function incidence() {
  const A=[0,1,4,27,38,59,171,238,389,749,1000,1299,1586,2158,2654,3311,3939];
  if(!trueB3(A))throw Error("input");
  const target=new Set(A), X=Array.from({length:60},(_,i)=>i-30),
        Y=Array.from({length:100},(_,i)=>i-20);
  const left=X.map(x=>Y.map((y,i)=>target.has(x+y)?i:-1).filter(i=>i>=0));
  const right=Y.map(y=>X.map((x,i)=>target.has(x+y)?i:-1).filter(i=>i>=0));
  const byMultiplicity={};
  for(let i=0;i<X.length;i++){
    const counts=Y.map(()=>0);
    for(const j of left[i])for(const k of right[j])if(k!==i)
      for(const l of left[k])if(l!==j)counts[l]++;
    for(const m of counts)byMultiplicity[m]=(byMultiplicity[m]||0)+1;
  }
  if(Object.keys(byMultiplicity).some(k=>Number(k)>2))throw Error("incidence bound failed");
  return {left:X.length,right:Y.length,edges:left.reduce((a,v)=>a+v.length,0),
          endpoint_pairs_by_number_of_nonbacktracking_paths:byMultiplicity};
}
function verify(){return {prime_field_graphs:[2,3,5,7].map(graph),integer_sum_incidence:incidence()};}
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(verify(),null,2));
