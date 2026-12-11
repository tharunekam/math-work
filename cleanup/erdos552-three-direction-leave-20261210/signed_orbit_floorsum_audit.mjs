// Exact BigInt signed floor sums, disjoint rational-envelope regions, and independent orbit sweep.
// Run: node signed_orbit_floorsum_audit.mjs
function audit(){
 const div=(a,b)=>{if(b<=0n)throw Error("denominator");return a>=0n?a/b:-((-a+b-1n)/b)};
 const min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
 let rounds=0,queries=0,pieces=0,primes=0,lengths=0,capacityChecks=0,maxPrime=0,signedChecks=0;
 function fs(n,m,a,b){
   let q=div(a,m),v=div(b,m),ans=q*n*(n-1n)/2n+v*n;
   a-=q*m;b-=v*m;
   while(true){
     rounds++;
     if(a>=m){ans+=n*(n-1n)/2n*(a/m);a%=m}
     if(b>=m){ans+=n*(b/m);b%=m}
     let y=a*n+b;if(y<m)return ans;
     [n,b]=[y/m,y%m];[a,m]=[m,a];
   }
 }
 function count(p,a,b,L){
   if(L===0n)return 0n;
   let low=[[a,-L,b],[-b,1n,a+b],[-(a+b),L+1n,a]],
       up=[[a,-1n,b],[-b,L,a+b],[-(a+b),p-L-1n,a]];
   let total=0n,X=(a+2n*b)*L/p;queries++;
   for(let i=0;i<3;i++)for(let j=0;j<3;j++){
     let lo=1n,hi=X;
     function le(f,g,strict=false){
       let c=f[0]*g[2]-g[0]*f[2],d=g[1]*f[2]-f[1]*g[2]-(strict?1n:0n);
       if(c>0n)hi=min(hi,div(d,c));
       else if(c<0n)lo=max(lo,-div(d,-c));
       else if(d<0n)hi=lo-1n;
     }
     for(let h=0;h<3;h++){if(h!==i)le(low[h],low[i],h<i);if(h!==j)le(up[j],up[h],h<j)}
     le(low[i],up[j]);
     if(hi<lo)continue;
     let n=hi-lo+1n,f=low[i],g=up[j];pieces++;
     let value=n+fs(n,g[2],g[0],g[0]*lo+g[1])+fs(n,f[2],-f[0],-f[0]*lo-f[1]);
     if(value<0n)throw Error("negative piece");total+=value;
   }
   return total;
 }
 function assert(v,m){if(!v)throw Error(m)}
 for(let n=0;n<=10;n++)for(let m=1;m<=12;m++)for(let a=-15;a<=15;a++)for(let b=-15;b<=15;b++){
   let brute=0n;for(let i=0;i<n;i++)brute+=div(BigInt(a*i+b),BigInt(m));
   assert(fs(BigInt(n),BigInt(m),BigInt(a),BigInt(b))===brute,"signed floor sum");signedChecks++;
 }
 const limit=100000,sieve=new Uint8Array(limit+1);for(let i=2;i*i<=limit;i++)if(!sieve[i])for(let j=i*i;j<=limit;j+=i)sieve[j]=1;
 for(let p=7;p<=limit;p+=6){
   if(sieve[p]||p>2000&&p%30!==7)continue;
   let a=0,b=0;for(let x=1;3*x*x<p;x++){let d=4*p-3*x*x,y=Math.floor(Math.sqrt(d));if(y*y===d&&(y-x)%2===0&&(y-x)/2>x){a=x;b=(y-x)/2;break}}
   assert(a>0&&a*a+a*b+b*b===p,"norm");
   let P=BigInt(p),A=BigInt(a),B=BigInt(b),h=(p-1)/2;
   let z=0;for(let x=1;x<p;x++)if((b*x)%p===a){z=x;break}
   let d=new Int32Array(h+2),seen=new Uint8Array(h+1);
   const abs=x=>Math.min(x,p-x);
   for(let x=1;x<=h;x++)if(!seen[x]){
     let tri=[x,abs(x*z%p),abs((x*z%p)*z%p)].sort((x,y)=>x-y);
     assert(new Set(tri).size===3,"orbit");for(let t of tri)seen[t]=1;
     d[tri[1]]++;d[tri[2]]--;
   }
   let e=0,arr=new Int32Array(h+1);
   for(let l=0;l<=h;l++){e+=d[l];arr[l]=e;if(p<=2000||l%Math.max(1,Math.floor(h/40))===0||l===h){assert(count(P,A,B,BigInt(l))===BigInt(e),"count "+p+" "+l);lengths++}}
   for(let k=2;k<=p-1;k+=p<=100?2:Math.max(2,2*Math.floor(p/80))){
     let budget=BigInt((p-1-k)/2),lo=0,hi=h;
     while(lo<hi){let l=Math.floor((lo+hi+1)/2);if(BigInt(l)+count(P,A,B,BigInt(l))<=budget)lo=l;else hi=l-1}
     let want=0;while(want<h&&want+1+arr[want+1]<=Number(budget))want++;
     assert(lo===want,"capacity "+p+" "+k);capacityChecks++;
   }
   primes++;maxPrime=p;
 }
 return {primes,maxPrime,lengths,capacityChecks,signedChecks,queries,pieces,euclideanRounds:rounds};
}
console.log(JSON.stringify(audit()));
