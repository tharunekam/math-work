function experiment(){
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a};
 const norm=([a,b])=>a*a+b*b;
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
 const isPrime=p=>{for(let d=2;d*d<=p;d++)if(p%d===0)return false;return p>1};
 const primes=(s,n)=>{let v=[];for(let p=s;p%4!==1;p++)s=p+1;for(let p=s;v.length<n;p+=4)if(isPrime(p))v.push(p);return v};
 const rep=p=>{for(let a=1;a*a<p;a++){let b=Math.floor(Math.sqrt(p-a*a));if(a*a+b*b===p)return [BigInt(a),BigInt(b)]}throw Error("rep")};
 const low=primes(5,64),high=primes(10009,64);
 const units=low.map((p,i)=>{const alpha=mul(rep(p),rep(high[i]));return {q:BigInt(p)*BigInt(high[i]),t:mul(alpha,alpha),alpha}});
 let cases=[],edges=0,decoders=0;
 for(const [m,k] of [[4,1],[4,2],[6,2],[6,3],[8,2],[8,4],[12,3],[12,4],[12,6],[16,4],[16,8]]){
  const n=m*m,g=k*k,s=m/k,A=[];
  for(let x=1;x<=m;x++)for(let y=1;y<=m;y++)A.push([BigInt(x),BigInt(y)]);
  const Q=units.slice(0,g).reduce((a,u)=>a*u.q,1n);
  let results={};
  for(const mode of ["tile","interleave","reflected"]){
   let palette=new Set(),G=0n,integerEdges=0,maxRadius=0n;
   let groups=Array.from({length:g},()=>new Set()),pinSets=A.map(()=>new Set());
   for(const c of A){
    let x=Number(c[0])-1,y=Number(c[1])-1;
    let j=mode==="interleave"?(x%k)*k+y%k:Math.floor(x/s)*k+Math.floor(y/s);
    let {q,t}=units[j];if(q<=8n*BigInt(m*m)||norm(t)!==q*q||gcd(gcd(t[0],t[1]),q)!==1n)throw Error("unit");
    let e=mode==="reflected"?-1n:1n;
    let b=[e*(q*c[0]+t[0]),e*(q*c[1]+t[1])];
    let scale=Q/q,br=norm(b)*scale*scale;if(br>maxRadius)maxRadius=br;
    for(let i=0;i<A.length;i++){
     let a=A[i],u=[a[0]-e*c[0],a[1]-e*c[1]];
     let num=q*(norm(u)+1n)-2n*e*(u[0]*t[0]+u[1]*t[1]);
     let d=gcd(num,q),den=q/d,key=`${num/d}/${den}`;
     if(num<=0n||((den===1n)!==(norm(u)===0n)))throw Error("erasure");
     if(den===1n)integerEdges++;
     if(norm([q*a[0]-b[0],q*a[1]-b[1]])!==q*num)throw Error("identity");
     palette.add(key);groups[j].add(key);pinSets[i].add(key);
     G=gcd(G,(Q/q)*num);edges++;decoders++;
    }
   }
   let side=mode==="interleave"?2*m-k:m+s-1;
   let expected=g*side*side-(mode==="reflected"?0:g-1);
   if(palette.size!==expected||groups.some(z=>z.size!==side*side)||G!==1n||maxRadius>=Q*Q*Q||integerEdges!==(mode==="reflected"?0:n))throw Error("palette");
   results[mode]={K:palette.size,integerEdges,minPin:Math.min(...pinSets.map(s=>s.size)),maxPin:Math.max(...pinSets.map(s=>s.size)),primitiveGcd:String(G),groupPalette:side*side,effectiveSubperiod:true};
  }
  cases.push({m,k,n,g,results});
 }
 return {low,high,edges,decoders,cases};
}
console.log(JSON.stringify(experiment(),null,2));
