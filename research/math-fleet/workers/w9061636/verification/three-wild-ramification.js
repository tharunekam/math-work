'use strict';
// Exact normalized valuation on Z[t]/(t^12-3). The two lifts below test the
// fourth-power displacement identity, without assuming they define automorphisms.
const N=12,z=()=>Array(N).fill(0n),one=z();one[0]=1n;
const add=(a,b)=>a.map((x,i)=>x+b[i]),sub=(a,b)=>a.map((x,i)=>x-b[i]);
const mul=(a,b)=>{let c=z();for(let i=0;i<N;i++)for(let j=0;j<N;j++){let e=i+j,n=a[i]*b[j];if(e>=N){e-=N;n*=3n;}c[e]+=n;}return c;};
const pow=(a,n)=>Array.from({length:n}).reduce(x=>mul(x,a),one),pi=z();pi[1]=1n;
const scalar=(a,n)=>a.map(x=>x*BigInt(n));
const val=a=>Math.min(...a.map((x,j)=>{if(x===0n)return Infinity;let d=0;while(x%3n===0n){x/=3n;d++;}return 12*d+j;}));
let checks=0,lowerBreakThree=0;
for(let i=2;i<=14;i++)for(let k=-4;k<=4;k++)for(let b=-4;b<=4;b++){
 if(k%3===0)continue;
 let pi2=add(pi,scalar(pow(pi,i),k)),u=add(one,scalar(pi,b)),u2=add(u,scalar(pow(pi,i),b));
 let j=val(sub(pi2,pi)),fourth=val(sub(pow(pi2,4),pow(pi,4))),move=val(sub(mul(pow(pi2,4),u2),mul(pow(pi,4),u)));
 if(j!==i||fourth!==i+3||move!==i+3)throw Error('valuation mismatch');
 if(move===6){if(i!==3)throw Error('wild break');lowerBreakThree++;}checks++;
}
console.log(JSON.stringify({field:'Q3[t]/(t^12-3)',valuationTests:checks,movementSixCases:lowerBreakThree,correspondingRamificationNumber:3}));
