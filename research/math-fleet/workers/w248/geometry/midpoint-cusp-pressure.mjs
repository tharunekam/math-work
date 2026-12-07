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

function checkBounds(certs,rows,density) {
 const byTheta=(t)=>certs.find(c=>c.theta===t);
 const margins=rows.map(([theta,c,s])=>{
   const z=byTheta(theta),den=2n*100000n*BigInt(z.logDen);
   const m=BigInt(theta+1)*den-BigInt(c)*BigInt(z.logUpper)-2n*BigInt(theta*s)*BigInt(z.logDen);
   if(m<=0n||s>=50000)throw Error('invalid cusp estimate');
   return {theta,c,s,marginNumerator:String(m),marginDenominator:String(den)};
 });
 const exceptional=density.map(([theta,c,e])=>{
   const z=byTheta(theta),den=2n*100000n*BigInt(z.logDen);
   const m=2n*BigInt(e)*BigInt(z.logDen)+BigInt(theta)*den-BigInt(c)*BigInt(z.logUpper);
   if(m<=0n||e>=100000)throw Error('invalid exceptional estimate');
   return {theta,c,exceptionExponent:e,marginNumerator:String(m),marginDenominator:String(den)};
 });
 return {margins,exceptional};
}

const packet=JSON.parse(readFileSync(new URL('borel-census/midpoint-cusp-pressure.json',import.meta.url),'utf8'));
const actual={contractions:packet.certificates.map(verifyCertificate),...checkBounds(packet.certificates,packet.rows,packet.density)};
if(JSON.stringify(actual)!==JSON.stringify(packet.expected))throw Error('recorded values disagree');
console.log(JSON.stringify(actual,null,2));
