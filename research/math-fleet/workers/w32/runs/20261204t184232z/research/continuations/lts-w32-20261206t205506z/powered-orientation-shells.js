function construct(){
 const mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u], norm=([x,y])=>x*x+y*y, gcd=(a,b)=>{while(b){let t=a%b;a=b;b=t}return a}, key=p=>p.join(","), pow=(z,e)=>{let w=[1n,0n];for(let i=0;i<e;i++)w=mul(w,z);return w};
 const primesets=[[[2,1],[3,2],[4,1],[10,1],[14,1],[20,1]],[[4,1],[5,2],[6,1],[20,1],[22,1],[24,1]]];
 // 24^2+1=577, 22^2+1=485 not prime; use 24,1 and 26,1=677.
 primesets[1][4]=[24,1];primesets[1][5]=[26,1];
 const isPrime=p=>{if(p<2)return false;for(let i=2;i*i<=p;i++)if(p%i===0)return false;return true};
 const code=[0,3,5,6],scopes=[];let pairs=0,primitive=0,powerTests=0,histEntries=0,tagPairs=0;
 for(let pi=0;pi<primesets.length;pi++){
  const gs=primesets[pi].map(z=>z.map(BigInt)),ps=gs.map(norm);if(!ps.every(x=>isPrime(Number(x)))||new Set(ps.map(String)).size!==6)throw Error("primes");
  for(let e of [1,2,3]){
   const pe=ps.map(p=>p**BigInt(e)),P=pe.reduce((a,b)=>a*b,1n);
   const base=[];
   for(let t of code)for(let u of code){let bits=t|(u<<3),z=[1n,0n];for(let i=0;i<6;i++){let [x,y]=gs[i];z=mul(z,pow([x,(bits>>i)&1?-y:y],e))}if(norm(z)!==P)throw Error("norm");base.push({bits,z})}
   if(new Set(base.map(x=>key(x.z))).size!==16)throw Error("base");
   for(let s of [1,2,4,8]){
    const A=[],B=[];for(let j=0;j<s;j++)for(let z of base){let a=BigInt(2*j+1),b=BigInt(-2*j-2);A.push({point:z.z.map(x=>a*x),z:z.z,t:z.bits,c:a});B.push({point:z.z.map(x=>b*x),z:z.z,t:z.bits,c:b})}
    const n=A.length;if(new Set([...A,...B].map(x=>key(x.point))).size!==2*n)throw Error("disjoint");
    const h=new Map(),h2=new Map();let g=0n,peak=0n;
    for(let a of A)for(let b of B){
     let [x,y]=a.point,[u,v]=b.point, N=(x-u)**2n+(y-v)**2n;
     let M=P*(a.c*a.c+b.c*b.c)-2n*a.c*b.c*(a.z[0]*b.z[0]+a.z[1]*b.z[1]);
     if(N!==M||N<=0n)throw Error("recount");
     h.set(N,(h.get(N)||0)+1);h2.set(M,(h2.get(M)||0)+1);g=gcd(g,N);pairs++;let cover=[false,false];
     for(let i=0;i<6;i++){let same=((a.t^b.t)>>i&1)===0;if(same){tagPairs++;if(N%pe[i])throw Error("orientation power")}if(N%pe[i]===0n)cover[i<3?0:1]=true;powerTests++}
     if(!cover.every(Boolean))throw Error("mixed cover");
    }
    for(const [k,v] of h)if(h2.get(k)!==v)throw Error("histogram");
    histEntries+=h.size;if(g===1n)primitive++;
    for(const a of [...A,...B])for(let x of a.point){if(x<0n)x=-x;if(x>peak)peak=x}
    let gridA=[],gridB=[],width=Math.ceil(Math.sqrt(n/2))*2;
    for(let j=0;j<n;j++){let i=j%(width/2),y=Math.floor(j/(width/2));gridA.push([2*i+(y%2),y]);gridB.push([2*i+1-(y%2),y])}
    let grid=new Set();for(let [x,y] of gridA)for(let [u,v] of gridB)grid.add((x-u)**2+(y-v)**2)
    scopes.push({pi,e,s,n,primes:ps.map(String),period:String(P),peak:String(peak),palette:h.size,grid:grid.size,gcd:String(g),A:A.map(x=>x.point.map(String)),B:B.map(x=>x.point.map(String)),histogram:[...h].map(([k,v])=>[String(k),v])});
   }
  }
 }
 return {pairs,powerTests,tagPairs,histEntries,primitive,scopes};
}
console.log(JSON.stringify(construct(),null,2));
