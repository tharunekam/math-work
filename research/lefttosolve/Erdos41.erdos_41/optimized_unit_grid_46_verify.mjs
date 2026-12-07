import {readFileSync} from 'node:fs';
const d=JSON.parse(readFileSync(new URL('optimized-unit-grid-46.json',import.meta.url),'utf8'));
const J=d.bins;
const K=Array.from({length:J+1},(_,j)=>BigInt(d.rankMantissas[j%d.m]) <<
  BigInt(d.rankExponent-Math.floor(j/d.m)-d.rankMantissaPrecision));
const cap=K.map(x=>x**3n);
const W=d.W.map(BigInt);
const G=d.G.map(BigInt);
const T=d.testEndpoints.map(([j,k])=>{if(j<0||k<0||j>=J||k>=J)throw Error('invalid endpoint pair');return cap[j]+cap[k];});
if(T.length===0||T.length>J+1||T.length!==G.length||W.length!==J)throw Error('array lengths');
while(T.length<J+1){T.push(T.at(-1));G.push(G.at(-1));}
if(K[0]!==2n**46n||K[J]!==2n**24n)throw Error('rank endpoints');
const H=BigInt(d.H), width=K.slice(0,J).map((x,j)=>x-K[j+1]);
for(let j=0;j<J;j++)if(width[j]<=0n||T[j]<T[j+1]||G[j]>G[j+1]||G[j]<0n)throw Error('nonmonotone partition');
let Q=0n,C=(T[J]+H)*G[J]**2n,S=0n;
for(let j=0;j<J;j++){
  Q+=width[j]*W[j]**4n;
  C+=(T[j]-T[j+1])*G[j]**2n;
  for(let k=0;k<J;k++){
    const pairCap=cap[j]+cap[k]; let lo=-1,hi=J+1;
    while(lo+1<hi){const mid=(lo+hi)>>1;if(T[mid]>=pairCap)lo=mid;else hi=mid;}
    if(lo>=0)S+=width[j]*width[k]*(W[j]**2n+W[k]**2n)*G[lo];
  }
}
const M=W.reduce((u,x)=>u>x?u:x)**4n,upper=(8n*H**2n*Q+16n*K[0]**3n*M*H)*C,lower=(H*S)**2n;
const result={rankQuartic:Q,signal:S,maxFourth:M,testCost:C,cost:upper,squaredSignal:lower,ratioPpm:1000000n*lower/upper};
for(const [key,x] of Object.entries(result))if(BigInt(d.budgets[key])!==x)throw Error('incorrect '+key);
if(lower<=upper)throw Error('no obstruction');
console.log(JSON.stringify({bins:J,orderedPairs:J*J,lowerRank:K[J].toString(),upperRank:K[0].toString(),ratioPerMillion:Number(result.ratioPpm)}));
