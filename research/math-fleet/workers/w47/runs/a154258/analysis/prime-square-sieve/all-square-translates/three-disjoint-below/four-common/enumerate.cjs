'use strict';
function finite(){
 const ds=[0n,1n,9n,25n],K=12,F=[0n,1n];
 while(F.length<=2*K+2)F.push(F.at(-1)+F.at(-2));
 if(F[K-3]<=25n)throw Error('cutoff');
 const entries=new Map;
 for(let s=2;s<=2*K;s++)for(let t=2;t<=K;t++){
  if(!(F[s]%2n||F[t]%2n))continue;
  const h=F[s]+F[t]**2n;
  if(!entries.has(h))entries.set(h,[]);
  entries.get(h).push([s,t])
 }
 const common=[...entries.keys()].filter(h=>ds.every(d=>entries.has(h+d))).sort((a,b)=>Number(a-b));
 const E=new Set([0n,...F]),Q=new Set(F.slice(2).map(x=>x*x));
 const embedded=S=>[...S].filter(c=>ds.every(d=>S.has(c+d))).map(String);
 const data={K,diameter:25,normalized:[0,1,9,25],eligible_rectangle_values:entries.size,finite_deficits:common.map(String),
  witnesses:common.map(h=>[String(h),ds.map(d=>entries.get(h+d))]),finite_fibonacci_translates:embedded(E),finite_square_translates:embedded(Q)};
 if(common.map(String).join()!=='2,3,5'||data.finite_fibonacci_translates.length||data.finite_square_translates.length)throw Error('unexpected');
 return data
}
module.exports={finite};
if(require.main===module)console.log(JSON.stringify(finite(),null,2));
