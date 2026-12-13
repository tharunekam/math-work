// Exact arithmetic relaxation of q=87, D=45 affine slice constraints.
import assert from 'node:assert/strict';
let first=[], second=[];
for(let k=1;k<=4;k++) for(let u=0;u<=k-1;u++)
 for(let a=0;a<=u;a++) for(let b=0;b<=u-a;b++){
  let c=u-a-b;
  if([a,b,c].every(x=>x%2===1)) first.push([k,u,a,b,c]);
 }
assert.deepEqual(first,[[4,3,1,1,1]]);
for(let n=0;n<=3;n++) for(let mask=0;mask<8;mask++) for(let mask2=0;mask2<8;mask2++){
 let x=[0,1,2].map(i=>(mask>>i)&1),y=[0,1,2].map(i=>(mask2>>i)&1);
 if(x.reduce((a,b)=>a+b,0)!==n||y.reduce((a,b)=>a+b,0)!==4-n) continue;
 if(x.some((v,i)=>(39-3*n+9*v)%2!==([3,0,0][i]%2))) continue;
 if(y.some(v=>(39-3*(4-n)+9*v)%2!==1)) continue;
 second.push([n,x,y]);
}
assert.deepEqual(second,[[1,[1,0,0],[1,1,1]]]);
console.log(JSON.stringify({first,second}));
