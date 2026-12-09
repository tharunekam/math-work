// Independently audit the thirteen source coefficients and the Newton polygon.
'use strict';
const md=(x,n)=>(x%n+n)%n;
const exp=[0,4,6,8,10,12,14,16,18,20,22,24,30];
const weight=[6,5,5,4,4,0,0,0,0,0,0,0,0];
let cases=0,points=0;
for(let i=-32;i<=32;i++)for(let j=-32;j<=32;j++){
 const x=BigInt(i),y=BigInt(j);
 if(md(x,3n)===0n||md(x**5n+y**3n,3n)===0n)continue;
 const c=[-9331200000n*(x**5n+y**3n)**2n,-21566250000n*x**7n*y+19440000000n*x**2n*y**4n,618890625n*x**8n-1944000000n*x**3n*y**3n,-6156000000n*x**4n*y**2n,517590000n*x**5n*y+51840000n*y**4n,248441500n*x**6n-133056000n*x*y**3n,17280000n*x**2n*y**2n,10443600n*x**3n*y,193350n*x**4n,89856n*y**2n,23760n*x*y,2460n*x**2n,1n];
 const u=[-12800000n*(x**5n+y**3n)**2n,-88750000n*x**7n*y+80000000n*x**2n*y**4n,2546875n*x**8n-8000000n*x**3n*y**3n,-76000000n*x**4n*y**2n,6390000n*x**5n*y+640000n*y**4n,248441500n*x**6n-133056000n*x*y**3n,17280000n*x**2n*y**2n,10443600n*x**3n*y,193350n*x**4n,89856n*y**2n,23760n*x*y,2460n*x**2n,1n];
 if(c.some((a,k)=>a!==3n**BigInt(weight[k])*u[k])||md(u[0],3n)===0n||md(u[5],3n)===0n)throw Error('coefficient mismatch '+[i,j]);
 cases++;
}
for(let den=1;den<=96;den++)for(let num=1;num<=4*den;num++){
 const scores=exp.map((n,k)=>n*num+weight[k]*den),min=Math.min(...scores);
 const mins=scores.map((a,i)=>a===min?i:-1).filter(i=>i>=0).join(',');
 const target=2*num<den?'5':2*num===den?'0,5':'0';
 if(mins!==target)throw Error('Newton minimum mismatch '+[num,den]);
 points++;
}
console.log(JSON.stringify({signedCoefficientCases:cases,positiveRationalSlopes:points,slopeBreak:'1/2',endpointDegrees:[0,12]}));
