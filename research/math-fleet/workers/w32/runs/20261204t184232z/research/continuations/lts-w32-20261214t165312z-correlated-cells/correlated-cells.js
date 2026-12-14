function experiment(){
 const assert=(v,msg)=>{if(!v)throw Error(msg)};
 const N=([x,y])=>{let z=x*x-x*y+y*y;assert(Number.isSafeInteger(z),"unsafe norm");return z}, mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u-y*v], cj=([x,y])=>[x-y,-y], add=([x,y],[u,v])=>[x+u,y+v], sc=([x,y],k)=>[k*x,k*y], sub=([x,y],[u,v])=>[x-u,y-v], det=([x,y],[u,v])=>x*v-y*u;
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a), prod=a=>a.reduce((x,y)=>x*y,1), mod=(a,p)=>(a%p+p)%p, factor=p=>{for(let x=1;x<=2*Math.sqrt(p)+2;x++)for(let y=1;y<=2*Math.sqrt(p)+2;y++)if(N([x,y])===p)return [x,y];throw Error("factor")}, gen=ps=>ps.map(factor).reduce(mul,[1,0]);
 let seed=923891, rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 const rows=[];let edges=0,pins=0,strictCount=0;
 for(const [ps,qs] of [[[7,13],[109,127]],[[13,19],[199,211]],[[7,13,19],[109,127]],[[19,31],[241,271]]]){
  const p=prod(ps),q=prod(qs),P=p*q,alpha=gen(ps),beta=gen(qs), tags=[[alpha,beta],[alpha,cj(beta)],[cj(alpha),beta],[cj(alpha),cj(beta)]], roots=new Map([...ps,...qs].map(r=>[r,Array.from({length:r},(_,x)=>x).filter(x=>(x*x+x+1)%r===0)]));
  const strict=(z,r)=>roots.get(r).filter(s=>mod(z[0]+s*z[1],r)===0).length===1;
  const pt=(h,i,j)=>{let [a,b]=tags[h];return add(mul(a,b),add(sc(a,q*i),sc(b,p*j)))};
  const spec=(U,V)=>{let S=new Set();for(const a of U)for(const v of V){S.add(N(sub(a.z,v.z)));S.add(N(sub(a.z,cj(v.z))))}return S.size};
  for(const t of [3,5,8]){
   const k=t*t,lim=4*t, all=Array.from({length:2*lim+1},(_,i)=>i-lim);
   const I=all.filter(i=>tags.every((_,h)=>ps.every(r=>strict(pt(h,i,0),r)))),J=all.filter(j=>tags.every((_,h)=>qs.every(r=>strict(pt(h,0,j),r))));
   const order=(a,b)=>Math.abs(a)-Math.abs(b)||a-b;
   const i0=I.slice().sort(order).slice(0,t),j0=J.slice().sort(order).slice(0,t); assert(i0.length===t&&j0.length===t,"not enough");
   const candidates=[0,1].map(h=>{const out=[];for(const i of I)for(const j of J)out.push({i,j,z:pt(h,i,j)});return out.sort((a,b)=>N(a.z)-N(b.z)||a.i-b.i||a.j-b.j)});
   const rect=[0,1].map(h=>i0.flatMap(i=>j0.map(j=>({i,j,z:pt(h,i,j)}))));
   const R2=Math.max(...rect.flat().map(v=>N(v.z)));
   const universe=candidates.map(xs=>xs.filter(v=>N(v.z)<=R2));
   const near=universe.map(xs=>xs.slice(0,k));assert(near.every(xs=>xs.length===k),"near quota");
   let best=near.map(xs=>xs.slice()), val=spec(...best);
   // fixed exact physical radius ceiling; only strictly improving moves.
   for(let step=0;step<180;step++){
    const h=rnd(2),u=rnd(k),pool=universe[h],v=pool[rnd(pool.length)];if(best[h].some(x=>x.i===v.i&&x.j===v.j))continue;
    let old=best[h][u];best[h][u]=v;let nv=spec(...best);if(nv<val)val=nv;else best[h][u]=old;
   }
   for(const [mode,masks] of [["rectangle",rect],["radial",near],["exchanged",best]]){
    const cells=[masks[0],masks[1],masks[1].map(v=>({...v,z:cj(v.z)})),masks[0].map(v=>({...v,z:cj(v.z)}))];
    const allpts=cells.flat(),radius=Math.max(...allpts.map(v=>N(v.z)));assert(radius<=R2,"radius");assert(new Set(allpts.map(v=>v.z.join(","))).size===4*k,"disjoint");
    for(const v of allpts)for(const r of [...ps,...qs])assert(strict(v.z,r),"non-strict");
    const palette=new Set(),caps=[];let maxFiber=0;
    for(const [a,c,common,other,idx] of [[0,1,p,q,"j"],[0,2,q,p,"i"],[3,1,q,p,"i"],[3,2,p,q,"j"]]){
     const local=new Set();
     for(const [u,w] of [[a,c],[c,a]]){
      const target=cells[w],group=new Map();
      for(const v of target){let x=v[idx],r=mod(x,other);if(!group.has(r))group.set(r,new Map());let g=group.get(r);g.set(x,(g.get(x)||0)+1)}
      const M=Math.max(...Array.from(group.values(),g=>g.size));
      const low=Array.from(group.values(),g=>Math.ceil(Math.max(...g.values())/2)).reduce((x,y)=>x+y,0);
      const D=det(...tags[w]);assert(3n*BigInt(common)*BigInt(other)**2n*BigInt(D)**2n*BigInt(M-1)**2n<=16n*BigInt(radius),"projection");
      for(const pin of cells[u]){
       const f=new Map(),residue=new Map();for(const v of target){let L=N(sub(pin.z,v.z));assert(L>0&&L%common===0&&gcd(L,other)===1,"support");let res=mod(v[idx],other);assert(!residue.has(L)||residue.get(L)===res,"residue");residue.set(L,res);f.set(L,(f.get(L)||0)+1);if(u===a)local.add(L);edges++}
       const mx=Math.max(...f.values());assert(mx<=2*M&&f.size>=low,"fiber cap");pins++;maxFiber=Math.max(maxFiber,mx);
      }
      caps.push({cell:w,common,other,M,low});
     }
     for(const L of local)palette.add(L);
    }
    assert(palette.size===spec(...masks),"conjugate replay");const primitive=[...palette].reduce(gcd,0)===1; if(primitive)strictCount++;
    rows.push({p,q,ps,qs,t,n:2*k,mode,palette:palette.size,radius2:radius,subperiod:BigInt(radius)<BigInt(P)**2n,primitive,maxFiber,caps,masks:masks.map(xs=>xs.map(v=>[v.i,v.j]))});
   }
  }
 }
 return {rows,edges_bidirectional:edges,pinned_rows:pins,primitive:strictCount};
}
console.log(JSON.stringify(experiment(),null,2));
