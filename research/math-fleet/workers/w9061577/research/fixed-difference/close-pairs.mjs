function cubeCF(H){
 function ev(F,x){return ((F[0]*x+F[1])*x+F[2])*x+F[3];}
 function integerPart(F){let lo=0n,hi=1n;while(ev(F,hi)<0n)hi*=2n;while(hi-lo>1n){let m=(hi+lo)>>1n;if(ev(F,m)<0n)lo=m;else hi=m;}return lo;}
 let F=[1n,0n,0n,-2n],p0=0n,p1=1n,q0=1n,q1=0n,out=[];
 while(q1<=H){const a=integerPart(F),p=a*p1+p0,q=a*q1+q0;out.push([p,q,a]);[p0,p1]=[p1,p];[q0,q1]=[q1,q];const [s,t,u]=F;F=[-ev(F,a),-(3n*s*a*a+2n*t*a+u),-(3n*s*a+t),-s];}
 return out;
}
function closePairs(n,lo,hi,R){
 const N=24n*BigInt(n),A=BigInt(lo),B=BigInt(hi),bound=BigInt(R),K=2n*bound*bound+2n;
 if(!Number.isSafeInteger(n)||n<1||n>1e7||!Number.isSafeInteger(R)||R<0||R>2000||B<A||A<N+bound+2n)throw Error("bounds");
 const abs=x=>x<0n?-x:x, ceil=(a,b)=>a>=0n?(a+b-1n)/b:a/b, floor=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b);
 const smallG=[];for(let t=1;t*t<=Number(N);t++){if(Number(N)%t===0){if(t%2)smallG.push(BigInt(t));const k=Number(N)/t;if(k!==t&&k%2)smallG.push(BigInt(k));}}
 smallG.sort((a,b)=>a<b?-1:1);
 const cf=cubeCF(B),forbidden=[];
 for(let p=5;p<=97;p++){let good=true;for(let d=2;d*d<=p;d++)if(p%d===0){good=false;break;}
   if(good&&!Array.from({length:p},(_,z)=>(z*z*z-z-Number(N))%p).includes(0))forbidden.push(p);}
 let sieve=1;const wheel=[];for(const p of forbidden){if(sieve*p>200000)break;wheel.push(p);sieve*=p;}const allow=new Uint8Array(sieve);
 // A forbidden prime divides neither g nor q in a true pair.
 for(let t=0;t<sieve;t++)if(wheel.every(p=>t%p))allow[t]=1;
 const found=new Set(),stats={convergents:cf.length,nearbyFractions:0,polynomialTests:0,integralQuotients:0};
 function check(p,q,g){
  if(!(p%2n)||p<q||p>2n*q)return;
  stats.nearbyFractions++;
  if(!allow[Number(q%BigInt(sieve))])return;
  const t=g*q,w=g*p;
  // Necessary congruence: q divides g^2*p^3-p+epsilon*N/g.
  const pm=p%q, base=(g*g*pm*pm*pm-pm)%q,ng=(N/g)%q;
  for(const e of [-1n,1n]){
   if((base+e*ng)%q!==0n)continue;
   stats.polynomialTests++;
   const num=w*w*w-w+e*N-2n*t*(t*t-1n),den=6n*t;
   if(num<0n || num%den)continue;const r2=num/den;
   if(r2>bound*bound)continue;stats.integralQuotients++;
   const k=BigInt(Math.round(Math.sqrt(Number(r2))));
   if(k*k!==r2||(t+k)%2n===0n)continue;
   const j=e*t,z=-e*w,a=(j+k-1n)/2n,b=(j-k-1n)/2n,c=(z-1n)/2n;
   const P=x=>x*(x+1n)*(2n*x+1n)/6n;if(P(a)+P(b)+P(c)!==BigInt(n))throw Error("mismatch");
   found.add([a,b,c].sort((x,y)=>x<y?-1:x>y?1:0).join(","));
  }
 }
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a;};
 for(const g of smallG){
   if(forbidden.some(p=>g%BigInt(p)===0n))continue;
   const qLo=ceil(A,g),qHi=B/g,maxB=ceil(K,g*g);
   for(let i=0;i+1<cf.length;i++){
     const [P,Q]=cf[i],[P0,Q0]=i?cf[i-1]:[1n,0n],Q1=cf[i+1][1];
     let low=qLo>Q?qLo:Q,high=qHi<Q1-1n?qHi:Q1-1n;if(low>high)continue;
     for(let b=-maxB;b<=maxB;b++){
       let localHigh=high;
       if(abs(b)>1n){const necessary=K*Q/(g*g*(abs(b)-1n));if(necessary<localHigh)localHigh=necessary;}
       if(localHigh<low)continue;
       let aLo=ceil(low-b*Q0,Q),aHi=floor(localHigh-b*Q0,Q);
       // For b=0 primitivity permits only a=1 in this positive-denominator interval.
       if(!b){if(aLo<=1n&&1n<=aHi)check(P,Q,g);continue;}
       for(let a=aLo;a<=aHi;a++){
         if(gcd(a,b)!==1n)continue;check(a*P+b*P0,a*Q+b*Q0,g);
       }
     }
   }
 }
 return {n,minJ:String(A),maxJ:String(B),maxDifference:R,gcdOptions:smallG.map(String),stats,found:[...found].sort()};
}
const args=process.argv.slice(2);
if(args[0]==="--receipt"){
 const control=closePairs(4,102,5000,4);
 if(control.found.join(";")!=="-56,-52,67")throw Error("known tangent-neighbor control failed");
 const search=closePairs(8782,211000,10n**200n,200);
 console.log(JSON.stringify({control,search},null,2));
}else{
 if(args.length!==4)throw Error("node close-pairs.mjs n minJ maxJ maxAbsDifference");
 console.log(JSON.stringify(closePairs(Number(args[0]),BigInt(args[1]),BigInt(args[2]),Number(args[3])),null,2));
}
