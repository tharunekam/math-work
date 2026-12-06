'use strict';

const assert = require('node:assert/strict');

// Real coordinates are (Re z1, Im z1, Re z2, Im z2). The cubic is
// Re(z1^2 z2 - i z1^3); C is the polarized real gradient.
function C(x,y) {
  const [a,b,c,d]=x, [e,f,g,h]=y;
  const real=a*e-b*f, imaginary=a*f+b*e;
  return [a*g-b*h+c*e-d*f+3*imaginary,
    -(a*h+b*g+c*f+d*e-3*real), real,-imaginary];
}
const dot=(x,y)=>x.reduce((sum,v,i)=>sum+v*y[i],0);
const add=(...rows)=>rows[0].map((_,i)=>rows.reduce((s,r)=>s+r[i],0));
const scale=(k,x)=>x.map(a=>k*a);
function scalarAt(x,M) {
  const F=C(x,x);
  return 5*dot(M(F),F)-4*dot(C(x,M(x)),F);
}
function activeAt(x,M,D) {
  const F=C(x,x), L=M(x);
  return add(C(x,D(x,x)),scale(-2,D(x,F)),scale(2,C(x,C(x,L))),
    scale(5,C(x,M(F))),scale(-2,C(L,F)));
}
function grid(last) {
  const points=[];
  for(let a=0;a<=last;a++)for(let b=0;b<=last;b++)
    for(let c=0;c<=last;c++)for(let d=0;d<=last;d++)points.push([a,b,c,d]);
  return points;
}
const zero=()=>[0,0,0,0];
const phase=x=>[-x[1],x[0],-x[3],x[2]];
const example=x=>[-x[1],x[0],2*x[3]+18*x[0],-2*x[2]+18*x[1]];
const maps=[];
for(let i=0;i<4;i++)for(let j=0;j<4;j++)maps.push(x=>{
  const y=zero();y[i]=x[j];return y;
});
const tensors=[];
for(let i=0;i<4;i++)for(let j=i;j<4;j++)for(let k=j;k<4;k++){
  const orbit=new Set([[i,j,k],[i,k,j],[j,i,k],[j,k,i],[k,i,j],[k,j,i]].map(x=>x.join(',')));
  const triples=[...orbit].map(s=>s.split(',').map(Number));
  tensors.push((x,y)=>{const z=zero();for(const [a,b,c] of triples)z[a]+=x[b]*y[c];return z;});
}
function rank(rows,p) {
  const mod=n=>(n%p+p)%p, pivots=new Map();
  for(const source of rows){
    assert.ok(source.every(Number.isSafeInteger));
    const v=source.map(mod);
    for(let i=0;i<v.length;i++){
      if(!v[i])continue;
      const pivot=pivots.get(i);
      if(pivot){const a=v[i];for(let j=i;j<v.length;j++)v[j]=mod(v[j]-a*pivot[j]);}
      else {
        let inv=1;while(mod(v[i]*inv)!==1)++inv;
        for(let j=i;j<v.length;j++)v[j]=mod(v[j]*inv);
        pivots.set(i,v);break;
      }
    }
  }
  return pivots.size;
}
function verify() {
  const scalar=[], complete=[], partner=[], augmented=[];
  for(const x of grid(4)){
    assert.equal(scalarAt(x,example),0);
    assert.equal(scalarAt(x,phase),0);
    const row=maps.map(M=>scalarAt(x,M));
    scalar.push(row);
    complete.push([...row,...Array(20).fill(0)]);
  }
  for(const x of grid(3)){
    const blocks=maps.map(M=>activeAt(x,M,zero));
    const dblocks=tensors.map(D=>activeAt(x,zero,D));
    const forcing=activeAt(x,example,zero);
    const expected=activeAt(x,v=>scale(3,phase(v)),(u,v)=>scale(-1,phase(C(u,v))));
    assert.deepEqual(expected,zero());
    for(let i=0;i<4;i++){
      const row=dblocks.map(d=>d[i]);
      partner.push(row);augmented.push([...row,forcing[i]]);
      complete.push([...blocks.map(m=>m[i]),...row]);
    }
  }
  const result={prime:1009,scalar_grid_points:625,active_grid_points:256,
    operator_columns:16,cubic_columns:20,scalar_rank:rank(scalar,1009),
    simultaneous_rank:rank(complete,1009),partner_rank:rank(partner,1009),
    augmented_counterexample_rank:rank(augmented,1009)};
  assert.equal(result.simultaneous_rank,35);
  assert.equal(result.partner_rank,20);
  assert.equal(result.augmented_counterexample_rank,21);
  return result;
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify()));
