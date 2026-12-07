"use strict";

function sets(n) {
  return Array.from({length:2**n},(_,mask)=>Array.from({length:n},(_,x)=>x).filter(x=>mask>>x&1));
}
function overlaps(A,B,C,p) {
  const right=new Set(B), third=new Set(C);
  let sum=0, maximum=0;
  for(let u=0;u<p;u++)for(let v=0;v<p;v++){
    const common=A.filter(x=>right.has((u+x)%p)&&third.has((v+x)%p)).length;
    sum+=common;maximum=Math.max(maximum,common);
  }
  if(sum!==A.length*B.length*C.length||maximum*p*p<sum)throw Error("Translated section identity");
  return maximum;
}
function run() {
  const grids=[];
  for(const p of [2,3,4,5]){
    const S=sets(p);
    let triples=0,translations=0;
    for(const A of S)for(const B of S)for(const C of S){overlaps(A,B,C,p);triples++;translations+=p*p;}
    grids.push({modulus:p,triples,translations});
  }
  const p=1009,n=6,L=31, shifts=[0,113,221];
  const high=new Map();
  for(let i=0;i<n;i++)for(let j=0;j<n;j++)high.set(i+L*j,j);
  const maps=shifts.map(s=>new Map(Array.from(high,([x,j])=>[(x+s)%p,j])));
  const I=Array.from({length:n},(_,x)=>x);
  let values=0;
  for(const x of I)for(const y of I)for(const z of I) {
    const coords=[x,y,z].map((i,k)=>(shifts[k]+L*i)%p);
    const vals=coords.map((v,k)=>maps[k].get(v));
    if(vals.some(v=>v===undefined)||vals.reduce((a,b)=>a*b,1)%p!==x*y*z%p)throw Error("Trilinear agreement");
    values++;
  }
  const lowTotals=new Map();let sums=0;
  for(let i=0;i<=6*(n-1);i++)for(let j=0;j<=6*(n-1);j++){
    const v=(i+L*j)%p;
    if(lowTotals.has(v)&&lowTotals.get(v)!==j)throw Error("Six-Freiman clash");
    lowTotals.set(v,j);sums++;
  }
  return {exact_intersection_checks:grids,rank_two_product:{prime:p,coordinate_size:high.size,
    shifts,common_step:L,length:n,ordered_grid_values:values,distinct_sixfold_sum_profiles:sums}};
}
if (require.main === module) process.stdout.write(JSON.stringify(run(),null,2)+"\n");
