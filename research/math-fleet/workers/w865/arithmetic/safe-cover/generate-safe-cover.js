'use strict';
function power(a,k,n){
 let z=1n;for(;k;k>>=1n,a=a*a%n)if(k&1n)z=z*a%n;return z;
}
function smallPrime(n){
 if(n<2)return false;
 for(let d=2;d*d<=n;d+=(d===2?1:2))if(n%d===0)return false;
 return true;
}
const sievePrimes=[];
for(let j=3;j<2500;j+=2)if(smallPrime(j))sievePrimes.push(j);
function inverse(a,p){let r=p,s=a,u=0,v=1;while(s){let q=Math.floor(r/s);[r,s]=[s,r-q*s];[u,v]=[v,u-q*v];}return (u%p+p)%p;}
function safeAt(n){
 const maxP=6n*n-7n,lowP=4n*n-1n;
 if(maxP<1000000000n){
   const begin=Number(58n*n/10n);
   for(let p=begin|1;BigInt(p)<=maxP;p+=2){
     if(smallPrime(p)&&smallPrime((p-1)/2))return {p:String(p),trial:true};
   }
   for(let p=Number(lowP)|1;p<begin;p+=2)if(smallPrime(p)&&smallPrime((p-1)/2))return {p:String(p),trial:true};
   throw Error('no safe prime in small interval');
 }
 const maxQ=(maxP-1n)/2n,minQ=(lowP-1n)/2n;
 const e=Math.ceil(maxQ.toString(2).length/2),step=1n<<BigInt(e);
 const rounded=q=>(q-1n+step-1n)/step;
 const desired=rounded(29n*n/10n),low=rounded(minQ),high=(maxQ-1n)/step;
 const congr=sievePrimes.map(p=>{const P=BigInt(p),inv=inverse(Number(step%P),p);return [p,(p-inv)%p,(p-3*inv*((p+1)/2)%p)%p];});
 function section(first,last){
  for(let start=first;start<=last;start+=32768n){
    const count=Number(last-start+1n>32768n?32768n:last-start+1n),blocked=new Uint8Array(count);
    for(const [p,x,y] of congr){const j=Number(start%BigInt(p));for(const z of [x,y])for(let i=(z-j+p)%p;i<count;i+=p)blocked[i]=1;}
    for(let i=0;i<count;i++)if(!blocked[i]){
      const k=start+BigInt(i),q=k*step+1n,p=2n*q+1n;
      if(power(2n,q-1n,q)!==1n||power(2n,q,p)!==p-1n)continue;
      for(let b=3n;b<250n;b++)if(power(b,(q-1n)/2n,q)===q-1n){
        return {p:String(p),e,base:String(b)};
      }
    }
  }
  return null;
 }
 const row=section(desired,high)||section(low,desired-1n);
 if(!row)throw Error('no certified prime in interval at '+n);
 return row;
}
function extend(rows,limit){
 const out=rows.slice();let n=out.length?(BigInt(out[out.length-1].p)+1n)/4n+1n:1024n;
 while(n<=limit){const z=safeAt(n);out.push(z);n=(BigInt(z.p)+1n)/4n+1n;}
 return out;
}
module.exports={safeAt,extend};
if(require.main===module)console.log(JSON.stringify(extend([],10n**BigInt(process.argv[2]||30)),null,2));
