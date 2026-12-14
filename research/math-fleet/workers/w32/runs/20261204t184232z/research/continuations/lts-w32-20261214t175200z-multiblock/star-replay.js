const fs=require('fs');
function replay(data){
 let edges=0,cases=0,wordChecks=0,escape=0,primitives=0;
 const check=(x,m)=>{if(!x)throw Error(m)},gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a,max=(a,b)=>a>b?a:b;
 const norm=([a,b])=>(a*a+3n*b*b)/4n,plus=([a,b],[c,d])=>[a+c,b+d],minus=([a,b],[c,d])=>[a-c,b-d],mult=([a,b],[c,d])=>[(a*c-3n*b*d)/2n,(a*d+b*c)/2n],transform=([x,y])=>[2n*BigInt(x)-BigInt(y),BigInt(y)];
 // Six unit orbit via repeated multiplication by 1+omega: transformed value (1,1).
 const rot=p=>mult(p,[1n,1n]);let rows=[];
 for(let r of data){
  const ps=r.ps.map(BigInt),P=ps.reduce((a,b)=>a*b,1n),fac=r.factors.map(transform);
  const gamma=t=>fac.reduce((a,[x,y],i)=>mult(a,[x,t>>i&1?-y:y]),[2n,0n]);
  function pts(C){return C.flatMap(({t,v})=>{let z=mult(gamma(t),transform(v));check(gcd(norm(transform(v)),P)===1n,"unit");let a=[];for(let k=0;k<6;k++){a.push({t,z});z=rot(z)}check(z.join(",")===a[0].z.join(","),"orbit");return a})}
  for(let row of r.rows)for(let stage of ["original","final"]){
   const x=row[stage],A=pts(x.A),B=pts(x.B),D=Array.from({length:64},()=>0n),part=new Map(),labels=new Set();let g=0n,R=0n;
   check(A.length===r.n&&B.length===r.n&&new Set([...A,...B].map(a=>a.z.join(","))).size===2*r.n,"distinct");
   for(let X of [A,B])for(let a of X){R=max(R,norm(a.z));for(let b of X)if(a.t===b.t)D[a.t]=max(D[a.t],norm(minus(a.z,b.z)))}
   for(let a of A)for(let b of B){let d=a.t^b.t,L=norm(minus(a.z,b.z));check(L>0n&&gcd(P,L)===ps.reduce((a,p,i)=>a*(d>>i&1?1n:p),1n),"edge support");labels.add(L);g=gcd(g,L);if(!part.has(d))part.set(d,new Set());part.get(d).add(L);edges++}
   check(g===1n&&R<P*P&&R===BigInt(x.stats.maxRadius)&&labels.size===x.stats.K,"stats");primitives++;
   check(part.size===16&&[...part.values()].reduce((a,b)=>a+b.size,0)===labels.size,"fingerprint count");
   for(let [d,s] of part){check(s.size===x.stats.wordCounts[d],"part");wordChecks++}
   for(let [t,d] of Object.entries(x.stats.diam))check(D[t]===BigInt(d),"diam");
   let escaped=Object.entries(x.stats.diam).every(([t])=>D[t]**2n>=P*P*ps[4]*ps[5]);
   check(escaped===x.stats.escape,"diameter escape");if(escaped)escape++;
   cases++;rows.push({ps:r.ps,n:r.n,mode:row.mode,stage,K:labels.size,escape:escaped})
  }
 }
 let combinatorialChecks=0;
 for(let b=2;b<=64;b++){
  let T=[0n,...Array.from({length:b-1},(_,i)=>1n+(1n<<BigInt(i+1)))],S=Array.from({length:b},(_,i)=>1n<<BigInt(i)),freq=new Map();
  for(let t of T)for(let s of S){let d=t^s;freq.set(d,(freq.get(d)||0)+1);combinatorialChecks++}
  check(freq.size===b+(b-1)*(b-2)/2&&freq.get(1n)===b&&[...freq].every(([d,c])=>d===1n||c===2),"star count")
 }
 return {cases,edges,wordChecks,escape,primitives,combinatorialChecks,rows};
}
console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(process.argv[2],'utf8'))),null,2));
