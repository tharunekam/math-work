function independent(K=100000){
 const B=4*(K+2), spf=new Int32Array(B+1), odd=[], powers=[];
 for(let i=2;i<=B;i++)if(spf[i]===0){for(let j=i;j<=B;j+=i)if(spf[j]===0)spf[j]=i}
 for(let n=3;n<=B;n+=2){let d=spf[n],v=n;while(v%d===0)v/=d;if(v===1)odd.push(n)}
 for(let q=4;q<=B;q*=2)powers.push(q);
 function lower(arr,x){let l=0,h=arr.length;while(l<h){let m=(l+h)>>1;if(arr[m]<x)l=m+1;else h=m;}return l}
 function forward(k){
  let i=lower(odd,k+3),j=lower(powers,k+2),lo=0,hi=-1,Lmin=0;
  for(;;){
   let qo=odd[i]||Infinity,qe=powers[j]||Infinity;
   let even=k*qe<(k+1)*qo;
   let q=even?qe:qo,A=(even?k:k+1)*q,Z=q*q;
   if(!Number.isFinite(q))throw Error("no tail");
   if(!Lmin)Lmin=A;
   if(A>hi+1)lo=A;
   hi=Math.max(hi,Z);
   if(Z>=2*A)return {T:lo,Lmin};
   if(even)j++;else i++;
  }
 }
 // Separate backward sweep, using prime-gap chain to seed a smaller tail.
 const primes=odd.filter(q=>spf[q]===q);let G=0;
 for(let i=1;i<primes.length;i++)G=Math.max(G,primes[i]-primes[i-1]);
 function backward(k){
  const a=k+1,p=Math.min(primes[lower(primes,a+G)],primes[lower(primes,2*a)]),q=powers[lower(powers,2*k)];
  let T=Math.min(a*p,k*q),Lmin=T;
  const candidates=[];
  for(let i=lower(odd,k+3);i<odd.length&&a*odd[i]<T;i++){let n=odd[i];candidates.push([a*n,n*n]);}
  for(let i=lower(powers,k+2);i<powers.length&&k*powers[i]<T;i++){let n=powers[i];candidates.push([k*n,n*n]);}
  candidates.sort((x,y)=>y[0]-x[0]);
  for(const [l,h] of candidates){Lmin=Math.min(Lmin,l);if(h+1>=T)T=Math.min(T,l)}
  return {T,Lmin};
 }
 let count=0,hash=2166136261,maximumOffset=-1,worstDegree=0,allFromFirst=0,allBands=0,offsets=new Array(72).fill(0),tested=0;
 for(let k=4;k<=K;k+=2){
  const f=forward(k),b=backward(k);if(f.T!==b.T||f.Lmin!==b.Lmin)throw Error("disagreement at "+k);
  if(f.T>2*f.Lmin)throw Error("multi component");
  if(f.T===f.Lmin)allFromFirst++;
  let c=0;while((k+c+1)**2<f.T)c++;
  if(c>maximumOffset){maximumOffset=c;worstDegree=k}
  if(c>=offsets.length)throw Error("offset too large");
  offsets[c]++;if(c===0)allBands++;
  for(const n of [k,f.T,f.Lmin]){hash=Math.imul(hash^(n>>>0),16777619)>>>0;hash=Math.imul(hash^Math.floor(n/2**32),16777619)>>>0}
  count++;
 }
 return {K,count,primeCount:primes.length,oddPrimePowerCount:odd.length,powerOfTwoCount:powers.length,allFromFirst,allBands,maximumOffset,worstDegree,exactRowComparisons:count,checksum32:hash.toString(16).padStart(8,"0"),offsets};
}
console.log(JSON.stringify(independent(),null,2));
