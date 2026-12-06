function experiment(){
 const blocksList=[[[5,13],[41,61]],[[5,17],[97,109]],[[13,29],[101,149]]];
 const norm=(a,b)=>(a[0]-b[0])**2+(a[1]-b[1])**2;
 const mod=(a,p)=>((a%p)+p)%p;
 const root=p=>{for(let i=1;i<p;i++)if(i*i%p===p-1)return i;throw Error("no root")};
 const covered=(a,b,blocks)=>blocks.every(bl=>bl.some(p=>norm(a,b)%p===0));
 const disk=(R)=>{let z=[];for(let x=-R;x<=R;x++)for(let y=-R;y<=R;y++)if(x*x+y*y<=R*R)z.push([x,y]);return z};
 const key=a=>a.join(",");
 const hist=(A,B)=>{let h=new Map();let e=0;for(let a of A)for(let b of B){let t=norm(a,b);if(!t)throw Error("overlap");h.set(t,(h.get(t)||0)+1)}return [...h].sort((a,b)=>a[0]-b[0])};
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const out=[];
 for(const blocks of blocksList)for(const n of [16,32,64,128]){
  let R=Math.ceil(Math.sqrt(n)*3), pool=disk(R);
  // Three physically close anchors, but distinct residue pairs; construct B by
  // their exact covered-degree ranking, then alternate full two-color updates.
  let A=[[0,0],[1,0],[0,1]],B=[];
  function best(opposite,count,old,anchors=[]){
    let forbidden=new Set(opposite.map(key)); let fixed=new Set(anchors.map(key));
    let ranked=pool.filter(a=>!forbidden.has(key(a))&&!fixed.has(key(a))).map(a=>{
     let h=new Set(),e=0;
     for(let b of opposite){let t=norm(a,b);h.add(t);if(covered(a,b,blocks))e++;}
     return {a,e,k:h.size,t:a[0]**2+a[1]**2};
    }).sort((x,y)=>y.e-x.e||x.k-y.k||x.t-y.t||x.a[0]-y.a[0]||x.a[1]-y.a[1]);
    return anchors.concat(ranked.slice(0,count-anchors.length).map(x=>x.a));
  }
  B=best(A,n,[]); A=best(B,n,[],A);
  for(let j=0;j<3;j++){B=best(A,n,B);A=best(B,n,A);}
  // exact total palette descent within 2n nearest physical candidates not in opposite color,
  // retaining >= 90% of starting edge coverage.
  let edgeCount=(A,B)=>A.reduce((s,a)=>s+B.reduce((t,b)=>t+Number(covered(a,b,blocks)),0),0);
  let e0=edgeCount(A,B), start=hist(A,B).length;
  let e=e0; let H=new Map(hist(A,B)); 
  for(let sweep=0;sweep<2;sweep++)for(let color=0;color<2;color++){
   let C=color?B:A,O=color?A:B;let used=new Set(C.concat(O).map(key));
   let candidates=pool.slice().sort((a,b)=>norm(a,[0,0])-norm(b,[0,0])||a[0]-b[0]||a[1]-b[1]).filter(a=>!used.has(key(a))).slice(0,2*n);
   for(let i=0;i<C.length;i++){
    let old=C[i], ds=O.map(b=>norm(old,b)), oldE=O.reduce((s,b)=>s+Number(covered(old,b,blocks)),0);
    let baseK=H.size;for(let t of ds){let c=H.get(t);if(c===1)H.delete(t);else H.set(t,c-1);}
    let best=null;
    for(let a of candidates){if(used.has(key(a)))continue;let nd=O.map(b=>norm(a,b)),ne=O.reduce((s,b)=>s+Number(covered(a,b,blocks)),0);
     if(10*(e-oldE+ne)<9*e0)continue;
     let k=H.size+new Set(nd.filter(t=>!H.has(t))).size;
     if(k<baseK&&(!best||k<best.k||k===best.k&&ne>best.ne))best={a,nd,ne,k};
    }
    if(best){used.delete(key(old));used.add(key(best.a));C[i]=best.a;e+=best.ne-oldE;ds=best.nd;}
    for(let t of ds)H.set(t,(H.get(t)||0)+1);
   }
  }
  let h=hist(A,B);if(JSON.stringify(h)!==JSON.stringify([...H].sort((a,b)=>a[0]-b[0]))||e!==edgeCount(A,B))throw Error("descent mismatch");
  // Choose three pins maximizing common covered neighbors among the 12 closest-to-origin
  // pins, with lexicographic minimum diameter tie-break. This is only a diagnostic.
  let pins=A.slice().sort((a,b)=>norm(a,[0,0])-norm(b,[0,0])||a[0]-b[0]||a[1]-b[1]).slice(0,12);
  let triple=null;
  for(let i=0;i<pins.length;i++)for(let j=i+1;j<pins.length;j++)for(let k=j+1;k<pins.length;k++){
   let P=[pins[i],pins[j],pins[k]],c=B.filter(b=>P.every(a=>covered(a,b,blocks))).length,d=Math.max(norm(P[0],P[1]),norm(P[0],P[2]),norm(P[1],P[2]));
   if(!triple||c>triple.c||c===triple.c&&d<triple.d)triple={P,c,d};
  }
  // Each block: oriented selections for three pins. Filter consistency, and
  // count index reciprocals with common denominator product p^2.
  let local=blocks.map(bl=>{
   let choices=bl.flatMap(p=>[[p,1],[p,-1]]),den=bl.reduce((d,p)=>d*BigInt(p)**2n,1n);
   let cnt=0,raw=0,weighted=0n,rawWeight=0n,cosets=new Map();
   for(let a of choices)for(let b of choices)for(let c of choices){
    let sel=[a,b,c], m=new Map(),ok=true;
    for(let i=0;i<3;i++){let [p,s]=sel[i],k=p+":"+s,v=mod(triple.P[i][0]+s*root(p)*triple.P[i][1],p);if(m.has(k)&&m.get(k)!==v)ok=false;m.set(k,v);}
    let index=[...m.keys()].reduce((d,k)=>d*BigInt(k.split(":")[0]),1n);raw++;rawWeight+=den/index;
    if(ok){cnt++;weighted+=den/index;cosets.set([...m].sort().map(x=>x.join("=")).join(";"),index);}
   }
   let dedupWeight=[...cosets.values()].reduce((s,i)=>s+den/i,0n);
   return {cnt,raw,weighted:String(weighted),rawWeight:String(rawWeight),den:String(den),dedup:cosets.size,dedupWeight:String(dedupWeight)};
  });
  let physical=pool.filter(b=>triple.P.every(a=>covered(a,b,blocks))).length;
  let result={blocks,n,R,A,B,h,start,edges:e,initialEdges:e0,primitive:h.reduce((g,[t])=>gcd(g,t),0),triple,local,physical};
  out.push(result);
 }
 return out;
}
console.log(JSON.stringify(experiment(),null,2));
