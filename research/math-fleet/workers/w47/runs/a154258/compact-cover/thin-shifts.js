"use strict";

// Admissible thinning in one supported progression, with its squared index fixed.
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a<0n?-a:a}
function fib(n){
 let a=0n,b=1n;
 for(const bit of n.toString(2)){
   const c=a*(2n*b-a),d=a*a+b*b;
   [a,b]=bit==="0"?[c,d]:[d,c+d];
 }
 return a;
}
function period(m){
 let a=0n,b=1n%m,k=0n;
 do{[a,b]=[b,(a+b)%m];k++}while(a!==0n||b!==1n%m);
 return k;
}
function smallPrimes(k){
 const ps=[];
 for(let p=2;p<=k;p++)if(ps.every(l=>p%l!==0))ps.push(p);
 return ps;
}
function cluster(M,r,s,t,k){
 if(M<=0n||s<2n||t<2n||!Number.isSafeInteger(k*k)||k<1)throw Error("invalid input");
 const x0=fib(s)+fib(t)**2n;
 if(gcd(r-x0,M)!==1n||!((fib(s)&1n)||(fib(t)&1n)))throw Error("unsupported seed");
 const T=period(2n*M), candidates=[];
 for(let i=0;i<k*k;i++){
   const j=s+BigInt(i)*T,x=fib(j)+fib(t)**2n;
   candidates.push({index:j,value:x});
 }
 let active=candidates;
 const trace=[];
 for(const p of smallPrimes(k)){
   if(M%BigInt(p)===0n)continue;
   const count=Array(p).fill(0);
   for(const x of active)count[Number(x.value%BigInt(p))]++;
   const omit=count.indexOf(Math.min(...count)),before=active.length;
   active=active.filter(x=>x.value%BigInt(p)!==BigInt(omit));
   trace.push({p,omit,before,after:active.length});
 }
 if(active.length<k)throw Error("cardinality invariant");
 const out=active.slice(0,k);
 return {M:String(M),r:String(r),s:String(s),t:String(t),k,
    basePeriod:String(T),rawChoices:k*k,greedySurvivors:active.length,trace,
    chosenIndices:out.map(q=>String(q.index)),maxShiftDecimalDigits:String(out.at(-1).value).length};
}
if(require.main===module){
 const [M,r,s,t,k]=process.argv.slice(2);
 console.log(JSON.stringify(cluster(BigInt(M),BigInt(r),BigInt(s),BigInt(t),Number(k)),null,2));
}
