import {ternaryCopositive} from './copositivity-three.mjs';

function stationaryComparison(q) {
 const n=q.length,I=q.map((_,i)=>i);
 if(I.some(i=>q[i][i]<0n))return false;
 const neg=(i,j)=>q[i][j]<0n;
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(neg(i,j)&&q[i][j]*q[i][j]>q[i][i]*q[j][j])return false;
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
   if(!neg(i,j)&&!neg(i,k)&&!neg(j,k))continue;
   const f=q[k][k],d=q[i][k]-f,e=q[j][k]-f;
   const a=q[i][i]-2n*q[i][k]+f,b=q[i][j]-q[i][k]-q[j][k]+f,c=q[j][j]-2n*q[j][k]+f,det=a*c-b*b;
   if(a<=0n||det<=0n)continue;const x=b*e-c*d,y=b*d-a*e;
   if(x>0n&&y>0n&&x+y<det&&f*det+d*x+e*y<0n)return false;
 }return true;
}

const limit=4,alphabet=Array.from({length:2*limit+1},(_,i)=>BigInt(i-limit));
let cases=0,accepted=0;
for(const a of alphabet)for(const b of alphabet)for(const c of alphabet)
for(const d of alphabet)for(const e of alphabet)for(const f of alphabet){
  const Q=[[a,b,c],[b,d,e],[c,e,f]];
  const exact=ternaryCopositive(a,b,c,d,e,f);
  if(exact!==stationaryComparison(Q))throw Error('algorithms disagree at '+Q.join('/'));
  cases++;if(exact)accepted++;
}
console.log(JSON.stringify({coefficient_range:[-limit,limit],cases,accepted,rejected:cases-accepted}));
