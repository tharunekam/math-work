import assert from 'node:assert/strict';

const masks = [594,165,330,660,297,1042,1029,1034,1044,1033,992,33,18];
const regular = [3,3,3,3,3,2,2,2,2,2,4,0,0];
const boundary = [21,21,37,37,21,16,21,21,21,21,42,16,5];
const mix = boundary.map((w,i) => 19*29*w + 300*regular[i]);
const adjacent = (i,j) => i !== j && (masks[i]&masks[j]) === 0;
const sum = a => a.reduce((x,y) => x+y,0);
function fraction(p,q) {
  let a=p, b=q;
  while (b) [a,b]=[b,a%b];
  return [p/a,q/a];
}
const triangles=[];
for(let i=0;i<13;i++) for(let j=0;j<i;j++) for(let k=0;k<j;k++)
  if(adjacent(i,j)&&adjacent(j,k)&&adjacent(i,k)) triangles.push([i,j,k]);
const graphEdges=[];
for(let i=0;i<11;i++) for(let j=0;j<i;j++) if((masks[i]>>j)&1) graphEdges.push([i,j]);
for(const m of masks) for(const [i,j] of graphEdges) assert.equal(((m>>i)&1)*((m>>j)&1),0);

function evaluate(weights) {
  const n = sum(weights), goal = n/2;
  assert(Number.isInteger(goal) && Number.isSafeInteger(n*n));
  const degrees=weights.map((_,i)=>sum(weights.map((w,j)=>adjacent(i,j)?w:0)));
  const markDegrees=regular.slice(0,11).map((_,i)=>sum(weights.map((w,j)=>(masks[j]>>i)&1?w:0)));
  const adjacency=weights.map((_,i)=>weights.reduce((s,_,j)=>s+(adjacent(i,j)?2**j:0),0));
  const mass=Array(2**weights.length).fill(0), edges=Array(mass.length).fill(0);
  for(let m=1;m<mass.length;m++) {
    const bit=m&-m,i=31-Math.clz32(bit),old=m-bit;
    mass[m]=mass[old]+weights[i];
    edges[m]=edges[old]+weights[i]*mass[old&adjacency[i]];
  }
  let minimum=Infinity, witness,feasible=0;
  for(let m=0;m<mass.length;m++) for(let p=0;p<weights.length;p++) {
    if((m>>p)&1)continue;
    const t=goal-mass[m];
    if(t<0||t>weights[p])continue;
    feasible++;
    const cost=edges[m]+t*mass[m&adjacency[p]];
    if(cost<minimum){minimum=cost;witness={full:m,pivot:p,residual:t}}
  }
  return {weights,total:n,degrees,markDegrees,
    minimum_degree_fraction:fraction(Math.min(...degrees),n),
    minimum_mark_degree_fraction:fraction(Math.min(...markDegrees),n),
    feasible_endpoints:feasible,half_edges:minimum,
    normalized_half_edges:fraction(minimum,n*n),witness};
}
const a=evaluate(boundary), b=evaluate(mix);
assert.deepEqual(a.minimum_degree_fraction,[1,3]);
assert.deepEqual(a.normalized_half_edges,[203,10000]);
assert.deepEqual(b.minimum_degree_fraction,[581,1740]);
assert.deepEqual(b.minimum_mark_degree_fraction,[581,1740]);
assert.deepEqual(b.normalized_half_edges,[202847359,10092000000]);
assert.equal(triangles.length,5);
function verifiedTriangleLottery(weights,certificate) {
  const n=sum(weights), edges=[];
  for(let i=0;i<13;i++)for(let j=0;j<i;j++)if(adjacent(i,j))edges.push([i,j]);
  const multiplicity=sum(certificate.policies.map(r=>r[2]));
  const costs=edges.map(()=>0);
  for(const [full,pivot,weight] of certificate.policies) {
    assert.equal((full>>pivot)&1,0);
    const x=weights.map((w,i)=>((full>>i)&1)?w:0);
    x[pivot]=n/2-sum(x);
    assert(x.every((v,i)=>v>=0&&v<=weights[i]));assert.equal(sum(x),n/2);
    edges.forEach(([i,j],k)=>costs[k]+=weight*x[i]*x[j]);
  }
  const charges=certificate.triangle_charges;
  assert.equal(charges.length,triangles.length);
  assert(charges.every(x=>Number.isSafeInteger(x)&&x>=0));
  for(const [k,[i,j]] of edges.entries()){
    const load=sum(triangles.map((t,l)=>t.includes(i)&&t.includes(j)?charges[l]:0));
    assert(load<=costs[k]);
  }
  const numerator=sum(costs)-sum(charges),denominator=n*n*multiplicity;
  assert(Number.isSafeInteger(denominator));assert.equal(numerator,certificate.numerator);
  assert.equal(denominator,certificate.denominator);assert(50*numerator<denominator);
  return {...certificate,verified_pairs:edges.length,normalized_upper:fraction(numerator,denominator)};
}
const certificates=[{"policies":[[3026,5,7],[5133,5,4],[3098,6,13],[5029,6,3],[3094,9,13],[4585,9,3]],"triangle_charges":[5365,2331,2331,435,405],"numerator":71671,"denominator":3870000},{"policies":[[5133,5,6],[3098,6,12],[5029,6,1],[3094,9,16],[4970,11,5]],"triangle_charges":[2718818214,0,259084077,180212815,201186630],"numerator":22388431801,"denominator":1211040000000}];
const corrected=[verifiedTriangleLottery(boundary,certificates[0]),verifiedTriangleLottery(mix,certificates[1])];
console.log(JSON.stringify({masks,original_mark_edges:graphEdges,triangles,boundary:a,interior:b,triangle_free_upper:corrected},null,2));
