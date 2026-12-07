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

function boundedPressure(t,s,M=180){const u=Array.from({length:M+1},(_,i)=>Array.from({length:5},(_,j)=>{const a=j+1+i/M,b=M/a,z=Math.min(M-1,Math.floor(b));return [z,b-z,Math.exp(t*(j+2)-s*Math.log(a))]}));let v=Array(M+1).fill(1),r=1;for(let i=0;i<50;i++){const n=u.map(row=>row.reduce((a,[j,g,w])=>a+w*((1-g)*v[j]+g*v[j+1]),0));r=n[0];v=n.map(y=>y/r)}return [r,v]}
function verifySlowFractionCosts(c) {
 const M=BigInt(c.cells),m=c.cells,S=BigInt(c.scale),V=c.values.map(BigInt),R=100371425n,Q=100000000n;
 if(m<1000||V.length!==m+1||V[0]!==S||V[m]<=S/2n)throw Error('mesh');
 for(let i=0;i<m;i++){if(V[i]<V[i+1]||(V[i]-V[i+1])*M>S)throw Error('slope');if(i&&V[i-1]+V[i+1]<2n*V[i])throw Error('convexity');}
 const qCache=Q**6n;if(R**6n>=2n*qCache)throw Error('curvature');
 const ceil=(a,b)=>(a+b-1n)/b;
 let gap=S;
 for(let i=0;i<=m;i++){
  let total=0n;
  for(let k=1;k<=5;k++){
   const d=BigInt(k*m+i),a=M*M,w=a%d;let j=Number(a/d);if(j>m)throw Error('domain');
   const field=(d-w)*V[j]+w*V[Math.min(m,j+1)];
   const lhs=S**16n*M**27n,rhs=d**27n;
   let bound=BigInt(Math.max(1,Math.ceil(Number(S)*(Number(M)/Number(d))**(27/16))));
   while(bound**16n*rhs<lhs)bound++;
   while((bound-1n)**16n*rhs>=lhs)bound--;
   total+=ceil(R**BigInt(k+1)*bound*field,Q**BigInt(k+1)*S*d);
  }
  const delta=V[i]-total;if(delta<gap)gap=delta;
 }
 if(8n*M*M*gap<=26n*S)throw Error('interpolation margin');
 // ln R >= 2(x+x^3/3) with x=(R-Q)/(R+Q).
 const a=R-Q,b=R+Q,lgN=2n*(3n*a*b*b+a**3n),lgD=3n*b**3n;
 // 27/16 - (3.7335) ln R <1.67365860, below known 2 delta_5.
 if(27n*100000000n*10000n*lgD-16n*37335n*lgN*100000000n>=167365860n*16n*10000n*lgD)throw Error('bad-word exponent');
 return {gridCells:m,gridScale:String(S),minimumNodeGap:String(gap),curvatureUpper:26,costCutoff:'3.7335 log n',badFractionTotalExponentUpper:'1.67365860'};
}
function cuspWindowArithmetic(cs){
 const Q=100000000n,k=10000n,b=i=>BigInt(cs.find(c=>c.theta===i).logUpper),Bx=441036811n,By=412042170n,ex=290406n,ey=270733n;
 if(b(14)>Bx||b(13)>By||(30n*k-ex)*b(29)+(ex-29n*k)*b(30)>2n*k*Bx||(28n*k-ey)*b(27)+(ey-27n*k)*b(28)>2n*k*By)throw Error('window pressure budget');
 if(2n*k*29n<=ex+ey)throw Error('determinant exponent nonpositive');
 const E=684628n*(Bx+By)*2n*k-(54n*k+ex+ey)*100000n*Q,D=4n*k*100000n*Q;
 if(E*1000000n>=1673614n*D)throw Error('lower shear window');
 const borelN=363280n*b(3)-3n*100000n*Q,borelD=100000n*Q;if(borelN*1000000n>=1673627n*borelD)throw Error('lower transporter window');
 const C=746701n,p=115740n,q=100000n,N=45,a=2n*q;
 let fact=1n;for(let i=1;i<=N;i++)fact*=BigInt(i);const den=p**BigInt(N)*fact;let num=0n,f=1n;
 for(let i=0;i<=N;i++){if(i)f*=BigInt(i);num+=a**BigInt(i)*p**BigInt(N-i)*(fact/f);}
 if(p*num*num<=(C-p)*num*den+p*den*den)throw Error('rotation budget');
 const L=10n**16n;let lg2=0n;for(let i=0;i<25;i++){const j=BigInt(2*i+1);lg2+=2n*L/(j*3n**j);}
 if(p*lg2*10000n<=8022n*q*L)throw Error('literal word multiplicity');
 return {shearRadiusLower:'6.84628 log n',aggregateShearExponentUpper:[String(E),String(D)],transporterRadiusLower:'3.63280 log n',aggregateTransporterExponentUpper:[String(borelN),String(borelD)],diameterBudgetForSelectedVertices:'7.46701 log n',minimumRotationFraction:'1.15740 log n',spellingExponent:'0.8022'};
}
const packet=JSON.parse(readFileSync(new URL('borel-census/bounded-five-cusp-window.json',import.meta.url),'utf8'));
// Floating point supplies a candidate positive vector only. Every resulting bound is checked by integer inequalities.
const cells=4000,scale=1000000000000;
const vals=boundedPressure(Math.log(1.00371425),27/16,cells)[1].map(v=>Math.round(scale*v));
const result={slow:verifySlowFractionCosts({cells,scale:String(scale),values:vals}),contractions:packet.certificates.map(verifyCertificate),window:cuspWindowArithmetic(packet.certificates)};
// Slight platform rounding in the optional candidate calculation is immaterial to the proof. Check the certified minimum margin, not its final rounding unit.
if(result.slow.minimumNodeGap<438000)throw Error('node height margin');
if(JSON.stringify(result.contractions)!==JSON.stringify(packet.expected.contractions)||JSON.stringify(result.window)!==JSON.stringify(packet.expected.window))throw Error('expected arithmetic');
console.log(JSON.stringify(result,null,2));
