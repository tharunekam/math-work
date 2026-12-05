function experiment(){
 const mod=(a,p)=>(a%p+p)%p, add=([a,b],[c,d])=>[a+c,b+d], mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], norm=([a,b])=>a*a+b*b, dot=([a,b],[c,d])=>a*c+b*d;
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 const divround=(x,d)=>x>=0n?(x+d/2n)/d:-((-x+d/2n)/d);
 const inv=(a,p)=>{for(let i=1n;i<p;i++)if(mod(a*i,p)===1n)return i;throw Error("inverse")};
 const factors=p=>{for(let a=1n;a*a<p;a++)for(let b=1n;a*a+b*b<=p;b++)if(a*a+b*b===p)return [a,b];throw Error("not split")};
 const bits=(t,i)=>(t>>i)&1, parity=t=>{let n=0;while(t){n^=t&1;t>>=1}return n};
 const tags=c=>Array.from({length:256},(_,t)=>t).filter(t=>parity(t&15)===c&&parity(t>>4)===c);
 function make(ps,t,mode,q){
   let z=[0n,0n],g=[1n,0n],rules=[];
   for(let i=0;i<ps.length;i++){
     let p=ps[i],a=factors(p),r=mod(-a[0]*inv(a[1],p),p),bit=bits(t,i);
     const rr=mode==="opposite"&&bit?mod(-r,p):r;
     const residue=BigInt(1+3*i+bit*2)%p;
     const otherR=mode==="opposite"&&!bit?mod(-r,p):r,otherC=BigInt(1+3*i+(1-bit)*2)%p;
     const L=([x,y])=>mod(x+rr*y,p);
     const h=mod((residue-L(z))*inv(L(g)||L(mul(g,[0n,1n])),p),p);
     z=add(z,mul(L(g)?g:mul(g,[0n,1n]),[h,0n]));
     g=mul(g,mode==="opposite"&&bit?[a[0],-a[1]]:a);
     rules.push([p,rr,residue,otherR,otherC]);
   }
   let den=norm(g),w=mul(z,[g[0],-g[1]]);
   z=add(z,mul(g,[-divround(w[0],den),-divround(w[1],den)]));
   let pool=[];
   for(let x=-4n;x<=4n;x++)for(let y=-4n;y<=4n;y++){
     let u=add(z,mul(g,[x,y]));
     if(rules.every(([p,r,c,s,d])=>mod(u[0]+r*u[1],p)===c&&mod(u[0]+s*u[1],p)!==d))pool.push(u);
   }
   pool.sort((a,b)=>norm(a)<norm(b)?-1:norm(a)>norm(b)?1:a[0]<b[0]?-1:a[0]>b[0]?1:a[1]<b[1]?-1:a[1]>b[1]?1:0);
   if(pool.length<q)throw Error("short pool");
   return pool.slice(0,q).map(u=>({u,t}));
 }
 let out=[];
 for(const raw of [[5,13,17,29,37,41,53,61],[5,13,17,29,101,109,113,137],[5,13,17,29,1009,1013,1021,1033]]){
  let ps=raw.map(BigInt);
  for(const mode of ["same","opposite"])for(const q of [1,2,4]){
   let A=tags(0).flatMap(t=>make(ps,t,mode,q)),B=tags(1).flatMap(t=>make(ps,t,mode,q));
   const n=A.length,all=new Set([...A,...B].map(({u})=>String(u)));
   if(all.size!==2*n)throw Error("not disjoint");
   let m=new Map(),m2=new Map(),max=0n,g=0n,vs=new Map(),minDiv=null;
   for(let {u:a,t:s} of A)for(let {u:b,t:t} of B){
    let dx=a[0]-b[0],dy=a[1]-b[1],d=dx*dx+dy*dy,D=1n;
    for(let i=0;i<8;i++)if(bits(s,i)===bits(t,i))D*=ps[i];
    if(D===1n||d%D!==0n||d===0n)throw Error("bad divisor");
    if(minDiv===null||D<minDiv)minDiv=D;
    m.set(d,(m.get(d)||0)+1);let v=String([dx,dy]);vs.set(v,(vs.get(v)||0)+1);g=gcd(g,d);if(d>max)max=d;
   }
   for(let {u:b} of B)for(let {u:a} of A){let d=norm(a)+norm(b)-2n*dot(a,b);m2.set(d,(m2.get(d)||0)+1)}
   if(m.size!==m2.size||[...m].some(([d,k])=>m2.get(d)!==k))throw Error("mismatch");
   out.push({primes:raw,mode,q,n,pairs:n*n,K:m.size,gcd:String(g),X:String(max),minDiv:String(minDiv),vectors:vs.size,maxVectorMultiplicity:[...vs.values()].reduce((a,b)=>Math.max(a,b),0),maxDistanceMultiplicity:[...m.values()].reduce((a,b)=>Math.max(a,b),0)});
  }
 }
 return out;
}
console.log(JSON.stringify(experiment(),null,2));
