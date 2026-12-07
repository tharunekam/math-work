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

function verifyReciprocalMarkov(rows,moments) {
 const S=10n**15n,M=1000000n,N=17,ceil=(a,b)=>(a+b-1n)/b,cache=new Map();
 function series(a,b){if(a===0n)return [0n,0n];let v=a,w=b,lo=0n,hi=0n;for(let j=0;j<N;j++){const den=BigInt(2*j+1)*w;lo+=2n*S*v/den;hi+=ceil(2n*S*v,den);v*=a*a;w*=b*b;}hi+=ceil(2n*S*v*b*b,BigInt(2*N+1)*w*(b*b-a*a));return [lo,hi];}
 const lg2=series(1n,3n);function logs(a,b){const key=a+','+b;if(cache.has(key))return cache.get(key);let k=0n;while(a>=2n*b){k++;b*=2n;}const z=series(a-b,a+b).map((v,i)=>v+k*lg2[i]);cache.set(key,z);return z;}
 function det(A){if(A.length===1)return A[0][0];return A[0].reduce((s,x,j)=>s+(j%2?-1n:1n)*x*det(A.slice(1).map(r=>r.filter((_,k)=>k!==j))),0n);}
 return rows.map(({radius,theta,lower,upper,transition})=>{const p=transition.map(r=>r.map(BigInt));if(p.length!==6||p.some(r=>r.length!==6||r.some(x=>x<=0n)||r.reduce((a,b)=>a+b,0n)!==M))throw Error('nonstochastic');
 const L=p.map((r,i)=>r.map((v,j)=>(i===j?M:0n)-v)),st=Array.from({length:6},(_,j)=>det(L.filter((_,i)=>i!==j).map(r=>r.filter((_,i)=>i!==j))));
 if(st.some((s,j)=>s<=0n||s*M!==st.reduce((a,v,i)=>a+v*p[i][j],0n)))throw Error('not stationary');
 const D=st.reduce((z,a,i)=>z+a*BigInt(i+2),0n),H=st.reduce((z,a,i)=>z+a*p[i].reduce((v,c)=>v+c*logs(M,c)[0],0n),0n)/(M*D);
 function growth(depth,side){let sum=0n;function walk(d,a,b,prob,i){if(d===depth){for(let k=0;k<6;k++)sum+=prob*p[i][k]*logs(BigInt(k+1)*b+a,b)[side];return;}for(let k=0;k<6;k++)walk(d+1,b,BigInt(k+1)*b+a,prob*p[i][k],k);}for(let k=0;k<6;k++)walk(1,1n,BigInt(k+1),st[k],k);const d=M**BigInt(depth)*D;return side?ceil(sum,d):sum/d;}
 const chiLo=growth(4,0),chiHi=growth(5,1),b=moments.find(x=>x.theta===theta),R=BigInt(radius),Q=100000n;
 if(2n*Q*S>=R*chiLo||H*Q<=2n*BigInt(lower)*chiHi)throw Error('lower bound failed '+radius);
 if(R*BigInt(b.logUpper)-2n*BigInt(theta)*Q*BigInt(b.logDen)>=4n*BigInt(upper)*BigInt(b.logDen))throw Error('upper bound failed '+radius);
 return {radiusPer100000:radius,lowerExponentPer100000:lower,upperExponentPer100000:upper,stationaryWeights:st.map(String),entropyPerLetterLowerScaled:String(H),normPerLetterScaled:[String(chiLo),String(chiHi)],scale:String(S)};
 });
}
const packet=JSON.parse(readFileSync(new URL('borel-census/reciprocal-marked-systole-spectrum.json',import.meta.url),'utf8'));
const got={positivePressure:packet.moments.map(verifyCertificate),exponents:verifyReciprocalMarkov(packet.rows,packet.moments)};
if(JSON.stringify(packet.expected)!==JSON.stringify(got))throw Error('unexpected outputs');console.log(JSON.stringify(got,null,2));
