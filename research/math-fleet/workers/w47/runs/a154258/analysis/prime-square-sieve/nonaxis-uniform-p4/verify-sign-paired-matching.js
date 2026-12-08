function verify(){
const F=[0n,1n];for(let i=2;i<=500;i++)F.push(F[i-1]+F[i-2]);const sq=x=>x*x;
let geometry=0,nonaxis=0,squareclassSpacing=0,local=0,orientation=0,graphs=0,collision=0;
function assert(b,m){if(!b)throw Error(m)}
const primes=[];for(let p=2;p<=503;p++)if(!primes.some(q=>q*q<=p&&p%q===0))primes.push(p);
for(let L=2;L<=12;L++){
 const A=[],B=[];for(let i=L;i<=2*L;i++)for(let j=3*L;j<=4*L;j++)A.push(F[i]+sq(F[j]));
 for(let s=10*L;s<=11*L;s++)for(let t=12*L;t<=13*L;t++)B.push([F[s]+sq(F[t]),s,t]);
 assert(new Set(A.map(String)).size===A.length,"A distinct");
 assert(new Set(B.map(x=>String(x[0]))).size===B.length,"B distinct");
 // Larger index k beyond 2*13L+3 has even its smallest ordinary gap larger than max displacement.
 const axis=new Set();const upper=2*13*L+3;
 for(let k=3;k<=upper;k++)for(let l=2;l<k;l++){
   axis.add(String(F[k]-F[l]));axis.add(String(sq(F[k])-sq(F[l])));
 }
 const maxD=B[B.length-1][0]-A[0];
 assert(F[upper-1]>maxD&&sq(F[upper+1])-sq(F[upper])>maxD,"axis cutoff");
 for(const u of A)for(const [v,s,t] of B){
   let d=v-u,c=F[s]-u;
   assert(d===sq(F[t])+c&&c>0n&&c<F[t]&&c<sq(F[t-3]),"geometry");
   assert(d>F[2*t-2]&&d<2n*F[2*t-3],"gap");
   assert(!axis.has(String(d)),"axis");geometry++;nonaxis++;
   assert(sq(F[t])<d&&d<sq(F[t]+1n),"nonsquare");
   for(const D of [1n,2n,3n,5n,7n,13n,37n]){
     // If d=Dk², next gap >=2sqrt(Dd)+D > F[t]; check squared form.
     assert(4n*D*d>sq(F[t]),"squareclass spacing");squareclassSpacing++;
   }
 }
}
for(const p of primes.filter(p=>p>7)){
 const roots=new Array(p).fill(0);
 for(let m=1;m<p;m++)roots[(m*m)%p]++;
 for(let d=0;d<p;d++){
   const a=roots[d],b=roots[(p-d)%p],u=p-1;
   assert((u-a)*(u-b)>=(p%4===3?u*(u-2):(u-2)*(u-2)),"local product");
   if(p%4===3&&d!==0)assert(a+b===2,"opposite quadratic signs");
   local++;
 }
 // Full-period preimage bounds, independent direct recurrence.
 const count=new Array(p).fill(0), count2=new Array(p).fill(0);let a=0,b=1,period=0;
 do{count[a]++;count2[a*a%p]++;[a,b]=[b,(a+b)%p];period++;assert(period<=2*p*p,"period");}while(a!==0||b!==1);
 assert(Math.max(...count)<=8&&Math.max(...count2)<=16,"period bound");collision+=2*p;
}
for(let d=210;d<=210*500;d+=210){
 let plus=1n,minus=1n,den=1n,bound=1n;
 for(const p of primes.filter(p=>p>7)){
  let a=0,b=0;for(let x=1;x<p;x++){let y=x*x%p;if(y===d%p)a++;if(y===(p-d%p)%p)b++;}
  const u=BigInt(p-1);plus*=u-BigInt(a);minus*=u-BigInt(b);den*=u;
  bound*=p%4===3?u*(u-2n):(u-2n)*(u-2n);
 }
 assert(plus*minus>=bound,"whole product");
 const chosen=plus>minus?plus:minus;
 assert(chosen*chosen>=bound&&chosen<=den,"orientation");orientation++;
}
for(let mask=1;mask<512;mask++){
 const rows=[0n,0n,0n],cols=[0n,0n,0n],usedR=[false,false,false],usedC=[false,false,false];let W=0n,k=0n;
 for(let e=0;e<9;e++)if(mask&(1<<e)){
  const i=Math.floor(e/3),j=e%3,w=BigInt(1+(e*13+mask*7)%19);W+=w;rows[i]+=w;cols[j]+=w;
  if(!usedR[i]&&!usedC[j]){usedR[i]=true;usedC[j]=true;k++;}
 }
 const D=[...rows,...cols].reduce((a,b)=>a+b*b,0n);assert(W*W<=2n*k*D,"maximal matching bound");graphs++;
}
return {geometry,nonaxis,squareclassSpacing,local,orientation,graphs,collision,exit:0};
}
console.log(JSON.stringify(verify(),null,2));
