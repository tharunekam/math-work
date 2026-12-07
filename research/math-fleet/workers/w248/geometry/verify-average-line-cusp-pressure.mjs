import {readFileSync} from 'node:fs';

function verifyCertificate(c) {
 const {theta, b}=c, R=BigInt(c.rhoN), Q=BigInt(c.rhoD), V=b.map(BigInt), n=theta;
 if(n<1||b.length!==n+1||V.some(a=>a<=0n))throw Error('invalid parameters');
 const D=R*(R-Q)**BigInt(n+1);
 const moments=[Q*Q*(R-Q)**BigInt(n)];
 let a=[1n];
 for(let m=1;m<=n;m++){
   let poly=0n;
   for(let j=0;j<a.length;j++)poly=poly*R+a[j]*Q**BigInt(j);
   moments.push(Q*Q*R*(R-Q)**BigInt(n-m)*poly);
   a=Array.from({length:m+1},(_,j)=>BigInt(j+1)*(a[j]||0n)+BigInt(m+1-j)*(a[j-1]||0n));
 }
 let maxRatio=0n;
 for(let j=0;j<=n;j++){
   let sum=0n,bin=1n;
   for(let i=0;i<=n-j;i++){
     sum+=bin*V[i]*moments[n-j-i];
     bin=bin*BigInt(n-j-i)/BigInt(i+1);
   }
   const den=V[j]*D;
   if(sum>=den)throw Error('contraction fails at '+j);
   const rounded=(sum*1000000000n+den-1n)/den;
   if(rounded>maxRatio)maxRatio=rounded;
 }
 const p=BigInt(c.logUpper),q=BigInt(c.logDen),M=120;
 let full=1n;
 for(let i=1;i<=M;i++)full*=BigInt(i);
 let expN=0n,fact=1n;
 for(let i=0;i<=M;i++){
   if(i>0)fact*=BigInt(i);
   expN+=p**BigInt(i)*q**BigInt(M-i)*(full/fact);
 }
 if(Q*expN<=R*q**BigInt(M)*full)throw Error('log majorant fails');
 return {theta:n,rho:[String(R),String(Q)],contractionRatioUpperBillionths:String(maxRatio),logUpper:c.logUpper,logDen:c.logDen};
}

function lineArithmetic(certs) {
 const a=29869081n,Q=100000000n,fac=Array(41).fill(1n);
 for(let i=1;i<fac.length;i++)fac[i]=fac[i-1]*BigInt(i);
 const M=40,den=Q**40n*fac[M];let num=0n;
 for(let i=0;i<=M;i++)num+=(4n*a)**BigInt(i)*Q**BigInt(M-i)*(fac[M]/fac[i]);
 if(num*num<=3n*num*den+den*den)throw Error('upper bound for log alpha failed');
 const beta6=BigInt(certs.find(v=>v.theta===6).logUpper),beta13=BigInt(certs.find(v=>v.theta===13).logUpper);
 return [[68500,91200],[68750,95100],[69000,99000],[69050,99761],[69060,99917],[69065,99995]].map(([c,ex])=>{
  const D=2n*10000n*Q*a;
  const E=BigInt(c)*(beta13+beta6)*a-10000n*Q*beta6-16n*D;
  if(E*100000n>=2n*BigInt(ex)*D)throw Error('line exponent failed at '+c);
  return {radiusPer10000:c,exceptionAndHitExponentPer100000:ex,upperNumerator:String(E),upperDenominator:String(D)};
 });
}

const packet=JSON.parse(readFileSync(new URL('borel-census/average-line-cusp-pressure.json',import.meta.url),'utf8'));
const r={contractions:packet.certificates.map(verifyCertificate),radii:lineArithmetic(packet.certificates)};
if(JSON.stringify(r)!==JSON.stringify(packet.expected))throw Error('recorded arithmetic');console.log(JSON.stringify(r,null,2));
