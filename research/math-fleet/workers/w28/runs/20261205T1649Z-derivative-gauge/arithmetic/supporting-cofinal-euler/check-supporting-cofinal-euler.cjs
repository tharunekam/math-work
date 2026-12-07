'use strict';
function main() {
 const primes=[3,5,7,11,13,17,19,23,29,31,37,41].map(BigInt);
 const bins=[0,0,0,1,1,1,2,2,2,3,3,3],t=[2,2,1,1],k=3,K=k+t.reduce((s,x)=>s+x-1,0);
 const masks=[],chosen=[];
 const bit=(m,i)=>(m>>i)&1;
 for(let m=0;m<1<<primes.length;m++){
  let num=1n,den=1n,w=1n,od=1n,size=0;const n=[0,0,0,0];
  for(let i=0;i<primes.length;i++)if(bit(m,i)){num*=primes[i]-1n;den*=primes[i];od*=primes[i]-1n;size++;n[bins[i]]++;}else w*=primes[i]-1n;
  const c={m,num,den,w,od,size,n};masks.push(c);const b=n.findIndex(x=>x>0);if(size===k&&n[b]>=t[b])chosen.push(c);
 }
 const ws=[[48,58],[58,64],[64,71],[71,80],[80,91]];
 const hit=(u,v,a,b)=>BigInt(a)*v<100n*u&&100n*u<BigInt(b)*v;
 let eligible=0,strict=0,palm=0,nonzero=0,coverMasks=0;
 for(const M of masks)if(M.size>=K){if(!chosen.some(S=>(S.m&M.m)===S.m))throw Error('missing dense-lowest-band subtuple');coverMasks++;}
 for(const [a,b]of ws){let goal=0n,covered=0n;
  for(const M of masks)if(M.size>=K&&hit(M.num,M.den,a,b)){eligible++;goal+=M.w;}
  for(const S of chosen){let lhs=0n,rhs=0n;
   for(const M of masks){if((M.m&S.m)===S.m&&hit(M.num,M.den,a,b))lhs+=M.w;if(hit(M.num*S.num,M.den*S.den,a,b))rhs+=M.w;}
   if(lhs*S.od>rhs)throw Error('Palm comparison');
   if(lhs*S.od<rhs)strict++;if(lhs>0n)nonzero++;covered+=lhs;palm++;
  }
  if(goal>covered)throw Error('event majorant');
 }
 const Q=10n**15n,up=(a,b)=>(a+b-1n)/b;
 function log(a,b){const v=a-b,w=a+b;if(v<0n||v>=w)throw Error('range');let s=0n,A=v,B=w;for(let j=0;j<22;j++){s+=2n*Q*A/(B*BigInt(2*j+1));A*=v*v;B*=w*w;}return [s,s+22n+up(2n*Q*A*w*w,B*45n*(w*w-v*v))];}
 const [l2,h2]=log(2n,1n),D=10n**6n,lo=1413841n,hi=1413842n;
 if(50n*lo*h2>=49n*D*Q||50n*hi*l2<=49n*D*Q)throw Error('theta enclosure');
 function J(a,b){let [l,h]=log(a,b);const A=5n*a-2n*b,B=5n*b,[ll,hh]=log(A,B);
  return [a*l/b-up(A*hh,B)-2n*Q/5n,up(a*h,b)-A*ll/B-2n*Q/5n];
 }
 const answer={masks:masks.length,eligibleMasksChecked:coverMasks,admissibleSubsets:chosen.length,windows:ws.length,positiveWindowMasks:eligible,palmChecks:palm,strictPalm:strict,nonzeroPalm:nonzero,scale:String(Q),log2:[String(l2),String(h2)],exponentI:J(7n,5n).map(String),strongExponent:[String(J(lo,D)[0]),String(J(hi,D)[1])]};if(BigInt(answer.strongExponent[0])<=BigInt(answer.exponentI[1]))throw Error('stronger exponent');
 return answer;
}
module.exports={main};if(require.main===module)console.log(JSON.stringify(main(),null,2));
