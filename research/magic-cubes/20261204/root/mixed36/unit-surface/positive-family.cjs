'use strict';
// t=m/n. Scale the tangent vector so every entry is an integer.
function rowAt(m,n){
  const p=[3n,4n,5n,-6n],v=[25n*m,25n*n,-9n*m-16n*n,0n];
  let A=0n,B=0n,L=0n;
  for(let i=0;i<4;i++){A+=p[i]*v[i]**2n;B+=v[i]**3n;L+=p[i]**2n*v[i];}
  if(L)throw Error('tangent condition');
  const r=p.map((x,i)=>B*x-3n*A*v[i]);
  if(r.reduce((sum,x)=>sum+x**3n,0n))throw Error('surface equation');
  return r;
}
const cases=[[-1n,1n],[0n,1n],[-999n,1000n],[-1001n,1000n],[-999999n,1000000n],[-1000001n,1000000n]];
for(const [m,n] of cases)console.log(JSON.stringify({m:String(m),n:String(n),R:rowAt(m,n).map(String)}));
