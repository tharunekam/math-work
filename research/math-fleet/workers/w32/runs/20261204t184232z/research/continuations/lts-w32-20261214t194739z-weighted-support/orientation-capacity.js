function capacityStudy(a,b){
 const norm=(x,y)=>x*x-x*y+y*y,sub=(a,b)=>[a[0]-b[0],a[1]-b[1]],mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c-b*d],add=([a,b],[c,d])=>[a+c,b+d],mod=(x,p)=>(x%p+p)%p,cmp=(a,b)=>a<b?-1:a>b?1:0;
 const isqrt=n=>{if(n<2n)return n;let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let b=(a+n/a)/2n;if(b>=a)return a;a=b}};
 const alpha=(p,r)=>{let v=2*Math.ceil(Math.sqrt(Number(p)));for(let x=-v;x<=v;x++)for(let y=-v;y<=v;y++)if(norm(BigInt(x),BigInt(y))===p&&mod(BigInt(x)+r*BigInt(y),p)===0n)return [BigInt(x),BigInt(y)];throw "generator"};
 const repTable=n=>{let A=new Int32Array(n+1),B=Math.ceil(Math.sqrt(4*n/3));for(let x=-B;x<=B;x++)for(let y=-B;y<=B;y++){let l=x*x-x*y+y*y;if(l>0&&l<=n)A[l]++}return A};
 const top=(M,mass)=>{let h=new Map(),max=0;for(let v of M.values()){if(!v)continue;max=Math.max(max,v);h.set(v,(h.get(v)||0)+1)}let rem=mass,k=0;for(let [v,n] of [...h].sort((a,b)=>b[0]-a[0])){if(rem<=0)break;let t=Math.min(n,Math.ceil(rem/v));rem-=t*v;k+=t}if(rem>0)throw "capacity";return {labels:M.size,max,lower:k}};
 const inc=(M,l,v)=>M.set(l,(M.get(l)||0)+v),val=(n,p)=>{let e=0;while(n%p===0n){e++;n/=p}return e};
 const cases=[...a.filter(x=>x.final.gcd==="1").map(x=>({...x,F:x.final,kind:"original_primitive"})),...b.map(x=>({...x,F:x.repaired,kind:"core_repaired"}))];
 let records=[],candidatePoints=0,orientationStrict=0,arithmeticDirections=0,latticeDirections=0,strictLattice=0,checks=0,skipped=0;
 for(let x of cases){
  const P=x.ps.map(BigInt),R=BigInt(x.F.R2),X=4n*R,roots=x.roots.map(BigInt),offset=x.offset.map(BigInt),G=P.map((p,i)=>alpha(p,roots[i])),prod=t=>P.reduce((s,p,i)=>t>>i&1?s*p:s,1n),tag=z=>P.reduce((s,p,i)=>mod(z[0]+roots[i]*z[1],p)===offset[i]?s|1<<i:s,0);
  const decode=L=>L.map(([t,x,y])=>({t,z:[BigInt(x),BigInt(y)]})),A=decode(x.F.A),B=decode(x.F.B),side=[];
  for(let [T,O] of [[A,B],[B,A]]){
   let cells=new Map();for(let a of T){if(!cells.has(a.t))cells.set(a.t,[]);cells.get(a.t).push(a.z)}
   let assignments=[];
   for(let [t,L] of cells){let sorted=O.slice().sort((a,b)=>cmp(prod(t&b.t),prod(t&a.t))||cmp(norm(...a.z),norm(...b.z)));let pin=sorted[0];assignments.push({t,L,pin,j:t&pin.t,q:t&~pin.t})}
   let total=assignments.reduce((s,a)=>s+X/prod(a.j),0n),maxQ=assignments.reduce((s,a)=>X/prod(a.j)>s?X/prod(a.j):s,0n);
   let table=total<=400000n?repTable(Number(maxQ)):null,plain=new Map(),oriented=new Map(),lattice=new Map(),eligible=0,perCell=[],ok=true;
   if(table)arithmeticDirections++;else skipped++;
   for(let a of assignments){
    let d=prod(a.j),pt=prod(a.t),quota=a.L.length;let g=[1n,0n];for(let i=0;i<P.length;i++)if(a.t>>i&1)g=mul(g,G[i]);if(norm(...g)!==pt)throw "ideal norm";
    if(table)for(let k=1;k<=Number(X/d);k++){
     let Rq=table[k];if(!Rq)continue;let l=BigInt(k)*d,D=P.reduce((s,p,i)=>a.q>>i&1?s*(val(l,p)+1):s,1);
     if(Rq%D!==0)throw "orientation divisibility";inc(plain,l,Math.min(quota,Rq));inc(oriented,l,Math.min(quota,Rq/D));
    }
    let bound=isqrt(16n*R/(3n*pt))+1n;if(bound>400n){ok=false;break}
    let cand=new Map(),set=new Set(),anchor=a.L[0];for(let u=-Number(bound);u<=Number(bound);u++)for(let v=-Number(bound);v<=Number(bound);v++){
     let z=add(anchor,mul(g,[BigInt(u),BigInt(v)]));if(norm(...z)>R||tag(z)!==a.t||O.some(o=>o.z[0]===z[0]&&o.z[1]===z[1]))continue;
     let l=norm(...sub(z,a.pin.z));if(l<=0n||l>X||l%d)throw "candidate";set.add(z.join(","));inc(cand,l,1);candidatePoints++;
    }
    for(let z of a.L){if(!set.has(z.join(",")))throw "missing actual target";checks++}
    for(let [l,v] of cand){
     if(table){let q=Number(l/d),D=P.reduce((s,p,i)=>a.q>>i&1?s*(val(l,p)+1):s,1);if(v>table[q]/D)throw "lattice exceeds orientation count"}
     inc(lattice,l,Math.min(quota,v));
    }
    eligible+=quota;perCell.push({t:a.t,s:a.pin.t,quota,candidates:set.size,labels:cand.size});
   }
   if(!ok){side.push({skipped:"radius enumeration ceiling",total:String(total)});continue}
   if(eligible!==T.length)throw "mass";let L=top(lattice,eligible),U=table?top(plain,eligible):null,V=table?top(oriented,eligible):null;
   if(L.lower>x.F.K||V&&V.lower>L.lower||U&&U.lower>V.lower)throw "bounds";
   if(V&&V.lower>U.lower)orientationStrict++;
   if(V&&L.lower>V.lower)strictLattice++;
   latticeDirections++;
   side.push({mass:eligible,quotients:String(total),plain:U,orientation:V,lattice:L,perCell});
  }
  records.push({ps:x.ps,h:x.h,kind:x.kind,n:x.F.n,K:x.F.K,R2:String(R),side});
 }
 return {configurations:records.length,candidatePoints,arithmeticDirections,latticeDirections,orientationStrict,strictLattice,actualTargetChecks:checks,arithmeticSkipped:skipped,records};
}
const fs=require('fs'); console.log(JSON.stringify(capacityStudy(JSON.parse(fs.readFileSync(process.argv[2])),JSON.parse(fs.readFileSync(process.argv[3])).records),null,2));
