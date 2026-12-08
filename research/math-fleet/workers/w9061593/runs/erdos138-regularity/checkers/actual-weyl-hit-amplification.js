const scenarios=[];
function signedDistance(n,d){const r=((n%d)+d)%d;return r*2n>d?r-d:r}
for(const N of [1024,2048,4096,8192,16384])for(const q of [1,2,3,4,5,7,9,13])for(const period of [3,5,8])for(const sign of [-1,1]){
  const S=[];for(let h=q;h<N;h+=q)if((h/q)%period!==1)S.push(h);
  const M=S.length,D=2*N,numerator=2*M-1;
  if(numerator*numerator*N<20*D*D)continue;
  const B=Math.ceil(4*D/numerator),K=Math.floor(numerator*N/(D*2*B));
  if(!(K>0&&Math.floor(N/B)+1<M&&B*K<M))throw Error('size');
  function collision(key){const seen=new Map();for(const v of S){const f=key(v);if(seen.has(f))return [seen.get(f),v];seen.set(f,v)}throw Error('no pair')}
  const [x,y]=collision(h=>Math.floor(h/B)),t=y-x;
  const [a,b]=collision(h=>h%(t*K)),k=(b-a)/t;
  if(!(0<t&&t<=B&&Number.isInteger(k)&&K<=k&&k<=N))throw Error('gap');
  const den=BigInt(101*q*N*N),beta=BigInt(101*N*N)+BigInt(sign*q),err=BigInt(q*N);
  const dist=h=>{const r=signedDistance(beta*BigInt(h),den);return r<0n?-r:r};
  if(S.some(h=>dist(h)>err))throw Error('hit');
  const dnum=BigInt(numerator),dden=BigInt(D);
  if(!(BigInt(t)*dnum<=5n*dden&&dnum*dnum*BigInt(N)*dist(t)<=40n*err*dden*dden))throw Error('amplification');
  if(!(BigInt(k)*dist(t)<=2n*err&&dist(t)>0n))throw Error('no-wrap');
  scenarios.push({N,q,period,sign,originalHits:M,t,k,K,nonzeroResidual:true})
}
const results={cases:scenarios.length,original_hits:scenarios.reduce((s,p)=>s+p.originalHits,0),minimum_short_step:Math.min(...scenarios.map(s=>s.t)),largest_short_step:Math.max(...scenarios.map(s=>s.t)),largest_amplification_factor:Math.max(...scenarios.map(s=>s.k)),smallest_long_pair_factor:Math.min(...scenarios.map(s=>s.k)),intervals:[...new Set(scenarios.map(s=>s.N))],all_residuals_nonzero:true,actual_pairs:true};
console.log(JSON.stringify(results,null,2));
