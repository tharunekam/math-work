function audit(K=100000, bruteK=10000){
 const B=4*(K+2), mark=new Uint8Array(B+1), primes=[], pp=new Uint8Array(B+1);
 for(let i=2;i<=B;i++)if(!mark[i]){primes.push(i);for(let j=i*i;j<=B;j+=i)mark[j]=1;for(let q=i;q<=B;q*=i){pp[q]=1;if(q>B/i)break;}}
 const fields=[];for(let q=3;q<=B;q++)if(pp[q])fields.push(q);
 const oddPrimes=primes.filter(p=>p>2);
 let G=0;for(let i=1;i<oddPrimes.length;i++)G=Math.max(G,oddPrimes[i]-oddPrimes[i-1]);
 function lower(arr,x){let l=0,h=arr.length;while(l<h){let m=(l+h)>>1;if(arr[m]<x)l=m+1;else h=m;}return l}
 function interval(k,q){return [(q%2===0?k:k+1)*q,q*q,q]}
 function tail(k,full){
  let a=k+1, q0=2;while(q0<2*k)q0*=2;
  let i=lower(oddPrimes,2*a), p2=oddPrimes[i]; if(!p2)throw Error("sieve");
  let p=full?p2:Math.min(p2,oddPrimes[lower(oddPrimes,a+G)]);
  if(p<a+2)throw Error("p too small");
  let T=Math.min(k*q0,a*p), Lmin=Infinity, data=[];
  // Include all intervals whose lower endpoint could be below the seed.
  for(let i=lower(fields,k+2);i<fields.length && k*fields[i]<T;i++){
   let q=fields[i],z=interval(k,q);
   if(z[0]<T){data.push(z);Lmin=Math.min(Lmin,z[0])}
  }
  Lmin=Math.min(Lmin,T);
  data.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
  for(let i=data.length-1;i>=0;i--)if(data[i][1]+1>=T)T=Math.min(T,data[i][0]);
  if(T>2*Lmin)throw Error("union minimality failed "+k);
  if(data.some(z=>z[0]<=T-1&&T-1<=z[1]))throw Error("tail predecessor covered");
  return {T,Lmin,p,q0};
 }
 let worstC={c:-1},worstDelta={delta:-1},worstRatio={ratio:-1},hist={},bounds={},sum=0,exact=0,compared=0,rows=[];
 for(let k=4;k<=K;k+=2){
  let t=tail(k,false),{T,Lmin}=t;
  if(k<=bruteK){let b=tail(k,true);if(T!==b.T||Lmin!==b.Lmin)throw Error("crosscheck "+k);compared++;}
  let s=Math.floor(Math.sqrt(T));if(s*s<T)s++;
  let c=Math.max(0,s-k-1),delta=T-k*k,ratio=delta/k;
  if(c>worstC.c)worstC={k,T,c};if(delta>worstDelta.delta)worstDelta={k,T,delta};if(ratio>worstRatio.ratio)worstRatio={k,T,ratio};
  hist[c]=(hist[c]||0)+1;sum+=c;if(T===Lmin)exact++;
  if([4,10,100,1000,10000,100000].includes(k))rows.push({k,T,Lmin,c});
  if([100,1000,10000,100000].includes(k))bounds[k]={maxC:worstC.c,worstK:worstC.k};
 }
 return {K,bruteK,fieldCount:fields.length,primeCount:oddPrimes.length,maxPrimeGap:G,degrees:K/2-1,compared,noGapFromFirstInterval:exact,worstC,worstDelta,worstRatio,hist,bounds,rows,meanC:sum/(K/2-1)};
}
console.log(JSON.stringify(audit(),null,2));
