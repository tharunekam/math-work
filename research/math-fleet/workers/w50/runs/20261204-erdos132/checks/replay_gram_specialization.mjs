// Determinant, residue and Turan checks for two exact planar lattices.
import assert from 'node:assert/strict';

function gcd(a, b) {
  a = Math.abs(a);
  b = Math.abs(b);
  while (b) [a,b] = [b,a%b];
  return a;
}
function gram([a,b,c,d,e,f]) {
  const u=a+b-d, v=a+c-e, w=b+c-f;
  return 8*a*b*c+2*u*v*w-2*a*w*w-2*b*v*v-2*c*u*u;
}
function lengths(points,triangular) {
  const edges=[];
  for(let i=0;i<points.length;i++) for(let j=i+1;j<points.length;j++) {
    const x=points[i][0]-points[j][0], y=points[i][1]-points[j][1];
    edges.push(x*x+y*y+(triangular?x*y:0));
  }
  return edges;
}
function quadruples(points,triangular) {
  const divisors={}, residueClasses={};
  let count=0, checks=0;
  for(let i=0;i<points.length;i++) for(let j=i+1;j<points.length;j++)
  for(let k=j+1;k<points.length;k++) for(let l=k+1;l<points.length;l++) {
    const ds=lengths([points[i],points[j],points[k],points[l]],triangular);
    assert.equal(gram(ds),0);
    const primitive=ds.map(x=>x/ds.reduce(gcd));
    const div=primitive.map(x=>x-primitive[0]).reduce(gcd);
    assert(div===1 || div===2);
    divisors[div]=(divisors[div]??0)+1;
    for(let m=2;m<=24;m++) {
      const t=ds[0]%m;
      if(ds.every(x=>x%m===t)){
        assert.equal(4*t**3 % m,0);
        residueClasses[m]=(residueClasses[m]??0)+1;
      }
      checks++;
    }
    count++;
  }
  return {quadruples:count,primitive_difference_gcd:divisors,residue_checks:checks,uniform_residue_occurrences:residueClasses};
}
function subsets(triangular) {
  const points=Array.from({length:16},(_,i)=>[i%4,Math.floor(i/4)]);
  const edges=[];
  for(let i=0;i<16;i++) for(let j=i+1;j<16;j++)
    edges.push([2**i+2**j,lengths([points[i],points[j]],triangular)[0]]);
  let applicable=0,nonempty=0,twoPopular=0,subsets=0;
  for(let mask=1;mask<65536;mask++) {
    const n=mask.toString(2).split('1').length-1;
    const freq=new Map();
    for(const [edge,d] of edges) if((mask&edge)===edge) freq.set(d,(freq.get(d)??0)+1);
    const popular=[...freq].filter(([,m])=>m>n).map(([d])=>d);
    const rare=freq.size-popular.length;
    const common=popular.length?popular.reduce(gcd):1;
    const primitive=popular.map(d=>d/common);
    if(primitive.length===0 || primitive.every(d=>d%4===primitive[0]%4 && d%2===1)) {
      applicable++;
      if(popular.length) nonempty++;
      if(popular.length>=2) twoPopular++;
      assert(n<=6*rare+3);
      assert(n*(n-1)/2<=Math.floor(n*n/3)+n*rare);
    }
    subsets++;
  }
  return {nonempty_subsets:subsets,applicable,nonempty_popular:nonempty,at_least_two_popular:twoPopular};
}
const grid=Array.from({length:49},(_,i)=>[i%7,Math.floor(i/7)]);
const sharp=lengths([[0,0],[1,0],[-1,1],[0,-1]],true);
assert.deepEqual(sharp,[1,1,1,3,3,3]);
let oddTests=0;
for(const base of [1,3]) for(let mask=0;mask<64;mask++) {
  const ds=Array.from({length:6},(_,i)=>base+4*((mask>>i)&1));
  assert.equal((gram(ds)%8+8)%8,4);
  oddTests++;
}
console.log(JSON.stringify({odd_residue_patterns:oddTests,sharp_mod_two_counterexample:sharp,
  square_lattice:quadruples(grid,false),triangular_lattice:quadruples(grid,true),
  square_subsets:subsets(false),triangular_subsets:subsets(true)},null,2));
