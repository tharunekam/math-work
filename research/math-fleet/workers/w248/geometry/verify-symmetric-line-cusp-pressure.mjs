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

function pairedLineExponents(certs){
 const Bx=268458800n,By=240117620n,Q=100000000n,K=10000n,b=i=>BigInt(certs.find(r=>r.theta===i).logUpper);
 const etaX=172918n,etaY=153480n;
 if(b(8)>Bx||b(7)>By)throw Error('prefix budgets');
 if((18n*K-etaX)*b(17)+(etaX-17n*K)*b(18)>2n*K*Bx)throw Error('long-end suffix budget');
 if((16n*K-etaY)*b(15)+(etaY-15n*K)*b(16)>2n*K*By)throw Error('short-end suffix budget');
 if(2n*K*(2n+8n+7n)<=etaX+etaY)throw Error('determinant exponent sign');
 const table=[[680000,81600],[685000,87940],[687500,91119],[690000,94297],[691000,95569],[692000,96840],[693000,98112],[694000,99383],[694300,99765],[694400,99892],[694450,99955],[694480,99993],[694485,999993]];
 return table.map(([radius,raw])=>{
 const D=4n*K*100000n*Q;
 const num=BigInt(radius)*(Bx+By)*2n*K-(30n*K+etaX+etaY)*100000n*Q;
 const aDen=raw===999993?1000000n:100000n;
 if(num*aDen>=2n*BigInt(raw)*D)throw Error('strict power saving at '+radius);
 return {radiusPer100000:radius,exceptionAndHitExponent:[raw,Number(aDen)],totalExponentUpper:[String(num),String(D)]};
 });
}
const packet=JSON.parse(readFileSync(new URL('borel-census/symmetric-line-cusp-pressure.json',import.meta.url),'utf8'));
const result={contractions:packet.certificates.map(verifyCertificate),radii:pairedLineExponents(packet.certificates)};
if(JSON.stringify(result)!==JSON.stringify(packet.expected))throw Error('recorded arithmetic');console.log(JSON.stringify(result,null,2));
