function replay(cases){
 const assert=(ok,m)=>{if(!ok)throw Error(m)},mod=(a,p)=>((a%p)+p)%p;
 const sq=([x,y])=>x*x+y*y;
 const gcd=(a,b)=>b===0n?a:gcd(b,a%b);
 function split(p){for(let a=1;a*a<p;a++)for(let b=Math.floor(Math.sqrt(p-a*a));b*b+a*a===p;b++)return[BigInt(a),BigInt(b)];throw Error("split")}
 let checks=0,mixed=0,pointChecks=0,profileChecks=0;const rows=[];
 for(const c of cases){
   const p0=BigInt(c.buffer[0]),p1=BigInt(c.buffer[1]),q=BigInt(c.q),Q=BigInt(c.Q),[dx,dy]=c.delta.map(BigInt),nd=dx*dx+dy*dy;
   assert(nd===p1&&Q*p0*p1===q,"scale");
   const mods=c.blocks.flatMap((arr,j)=>arr.map((p,k)=>{const[a,b]=split(p);return{j,k,p:BigInt(p),a,b}}));
   const H=c.components.map(a=>a.map(z=>z.map(BigInt)));
   const base=c.points.map(x=>({t:x.t,z:x.z.map(BigInt)}));
   for(let mode of ["original","scalar-separated"]){
     const points=base.map(({t,z:[x,y]})=>{let m=mode==="scalar-separated"&&t.at(-1)===1?p0-1n:0n;let [u,v]=H.at(-1)[1];return{t,z:[x+m*u,y+m*v]}});
     const n=points.length;assert(n===c.n&&n===2*4**c.blocks.length,"size");
     const S=new Set(points.map(a=>a.z.join(",")));assert(S.size===n&&points.every(a=>!S.has(a.z.map(z=>-z).join(","))),"disjoint");
     let X=0n,G=0n,minPin=n,maxPin=0,K=new Map(),P=new Map(),F=new Set(),R=[new Set(),new Set(),new Set()],erased=0;
     for(const a of points){
       const [x,y]=a.z;let z2=sq(a.z);if(z2>X)X=z2;
       let recx=0n,recy=0n;for(let j=0;j<a.t.length;j++){const[u,v]=H[j][a.t[j]];let factor=mode==="scalar-separated"&&j===a.t.length-1&&a.t[j]===1?p0:1n;recx+=factor*u;recy+=factor*v}
       assert(recx===x&&recy===y,"component reconstruction");
       for(const s of mods){let chosen=mod(s.a*x+s.b*y,s.p)===0n,opposite=mod(s.a*x-s.b*y,s.p)===0n;assert(chosen===(a.t[s.j]!==s.k)&&!opposite,"point type");pointChecks++}
       let pin=new Set();
       for(const b of points){
         mixed++;let [u,v]=b.z,L=sq(a.z)+sq(b.z)+2n*(x*u+y*v);assert(L>0n,"positive");G=gcd(G,L);pin.add(L);
         const pair=a.t.map((t,j)=>t<=b.t[j]?[t,b.t[j]]:[b.t[j],t]),profile=pair.map(t=>t.join(":")).join("|");
         if(P.has(profile))assert(P.get(profile)===L,"profile consistency");else P.set(profile,L);
         if(!K.has(L))K.set(L,new Set());K.get(L).add(profile);
         const v0=a.t.at(-1)+b.t.at(-1);R[v0].add(String(mod(L,p0)));
         let f=[];
         for(const s of mods){checks++;const selected=Number(a.t[s.j]===s.k)+Number(b.t[s.j]===s.k);
           const chosen=mod(s.a*(x+u)+s.b*(y+v),s.p)===0n,opposite=mod(s.a*(x+u)-s.b*(y+v),s.p)===0n;
           assert(chosen===(selected===0)&&opposite===(selected===1),"edge orientation");assert((L%s.p!==0n)===(selected===2),"norm fingerprint");if(selected===2)f.push(s.p.toString());if(selected===1)erased++;
         }F.add(f.join(","));
       }minPin=Math.min(minPin,pin.size);maxPin=Math.max(maxPin,pin.size);
     }
     let collisions=0,hist={};for(const [label,profiles] of K){hist[profiles.size]=(hist[profiles.size]||0)+1;if(profiles.size>1){assert(profiles.size===2,"only pairs");let [a,b]=[...profiles].map(s=>s.split("|"));assert(a.at(-1)==="0:0"&&b.at(-1)==="0:0","buffer match");for(let j=0;j<c.blocks.length;j++){assert(new Set([...a[j].split(":"),...b[j].split(":")]).size===4,"complement");profileChecks++}collisions++}}
     assert(P.size===3*10**c.blocks.length&&collisions===6**c.blocks.length/2&&K.size===P.size-collisions,"exact formula");
     assert(G===1n&&X<q*q,"primitive subperiod");
     if(mode==="scalar-separated"){assert(R.every(s=>s.size===1)&&new Set(R.flatMap(x=>[...x])).size===3,"disjoint buffer residues")}
     if(mode==="original"){assert(X===BigInt(c.X)&&K.size===c.K&&F.size===c.fingerprints&&erased===c.erased,"original receipt")}
     rows.push({mode,n,K:K.size,V:P.size,collisions,bufferNormResidues:R.map(s=>[...s]),gcd:String(G),X:String(X),radiusOverPeriod:Math.sqrt(Number(X)/Number(q*q)),minPin,maxPin,erased,fingerprints:F.size,hist});
   }
 }
 return {kind:"research-only exact same-worker replay",mixed,checks,pointChecks,profileChecks,rows};
}
const fs=require('fs'); console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(__dirname+'/complement-reflection.json','utf8'))),null,2));
