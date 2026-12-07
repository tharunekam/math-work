import {readFileSync} from 'node:fs';

function verifyCertificate(c) {
 const {theta, b}=c, R=BigInt(c.rho), V=b.map(BigInt), n=theta;
 if(n<1||b.length!==n+1||V.some(a=>a<=0n))throw Error('invalid parameters');
 const D=R*(R-1n)**BigInt(n+1);
 const moments=[(R-1n)**BigInt(n)];
 let a=[1n];
 for(let m=1;m<=n;m++){
   let poly=0n;
   for(const v of a)poly=poly*R+v;
   moments.push(R*(R-1n)**BigInt(n-m)*poly);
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
 if(expN<=R*q**BigInt(M)*full)throw Error('log majorant fails');
 return {theta:n,rho:String(R),contractionRatioUpperBillionths:String(maxRatio),logUpper:c.logUpper,logDen:c.logDen};
}

function checkMargins(certificates,rows){
 return rows.map(([theta,c,d,s,m])=>{
   const v=certificates.find(z=>z.theta===theta),P=BigInt(v.logUpper),Q=BigInt(v.logDen);
   const margin=BigInt(2*theta+1)*BigInt(d)*BigInt(m)*Q-BigInt(c)*P*BigInt(m)-BigInt(theta-2)*BigInt(s)*BigInt(d)*Q;
   if(margin<=0n)throw Error('exponent margin failed at '+[c,d,s,m]);
   return {c:[c,d],s:[s,m],marginNumerator:String(margin),marginDenominator:String(BigInt(d)*BigInt(m)*Q)};
 });
}

const input=JSON.parse(readFileSync(new URL('borel-census/symmetric-power-vectors.json',import.meta.url),'utf8'));
const result={contractions:input.certificates.map(verifyCertificate),margins:checkMargins(input.certificates,input.rows)};
if(JSON.stringify(result)!==JSON.stringify(input.expected))throw Error('recorded answers disagree');
console.log(JSON.stringify(result,null,2));
