function testOrder(n) {
  function isPrime(x) {
    for (let d=2; d*d<=x; d++) if (x%d===0) return false;
    return true;
  }
  function power(a,k,p) {
    let r=1;
    while (k) { if(k%2) r=r*a%p; a=a*a%p; k=Math.floor(k/2); }
    return r;
  }
  let p=n+1;
  while (!isPrime(p)) p+=n;
  const divisors=[];
  for(let d=2;d<=n;d++) if(n%d===0&&isPrime(d)) divisors.push(d);
  let g=0;
  for(let b=2;!g;b++){ const x=power(b,(p-1)/n,p); if(divisors.every(q=>power(x,n/q,p)!==1))g=x; }
  const root=[1];for(let i=1;i<n;i++)root.push(root[i-1]*g%p);
  const ix=k=>(k%n+n)%n, mod=k=>(k%p+p)%p;
  const C=root.map((x,i)=>mod(x+root[ix(-i)])),w=n/3;
  const r=mod(root[w]-root[n-w]),images=new Map();
  for(let v=0;v<n;v++){const s=mod(r*(root[v]-root[ix(-v)]));if(!images.has(s))images.set(s,[]);images.get(s).push(v);}
  let joined=0, small=0, survivors=0,bad=0;
  for(let a=0;a<n;a++)for(let b=0;b<n;b++)for(const v of images.get(mod(C[b]-C[a]))||[]){
    joined++;
    if([a,b,v].every(x=>(420*x)%n===0)){small++;continue;}
    const tags=new Map();
    for(const [i,sign] of [[a,1],[-a,1],[b,-1],[-b,-1],[w+v,1],[-w+v,-1],[w-v,-1],[-w-v,1]]){
      const tag=ix(210*i);tags.set(tag,mod((tags.get(tag)||0)+sign*root[ix(i)]));
    }
    if([...tags.values()].some(x=>x!==0))continue;
    survivors++;
    if(ix(3*(a+b))!==0 && ix(3*(a-b))!==0)bad++;
  }
  if(bad)throw Error("outside chord");
  return {order:n,prime:p,generator:g,joined,small,offGridPassingFibers:survivors,bad};
}
console.log(JSON.stringify([24,54,66,96,156,198,330,504,630,840,1050,1260,1680,2310,2520].map(testOrder),null,2));
