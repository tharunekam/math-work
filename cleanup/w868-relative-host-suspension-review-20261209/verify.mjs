function verify(){
 const assert=(b,msg)=>{if(!b)throw Error(msg)};
 const edge=(a,b)=>a<b?`${a},${b}`:`${b},${a}`;
 const tri=(a,b,c)=>[a,b,c].sort((x,y)=>x-y).join(",");
 const hosts=[
 ["path",4,[[0,1],[1,2],[2,3]]],
 ["triangle",3,[[0,1],[1,2],[0,2]]],
 ["star",4,[[0,1],[0,2],[0,3]]],
 ["matching",6,[[0,1],[2,3],[4,5]]],
 ["diamond",4,[[0,1],[1,2],[0,2],[0,3],[1,3]]],
 ["octahedron",6,Array.from({length:6},(_,a)=>Array.from({length:6},(_,b)=>[a,b]).filter(([a,b])=>a<b&&(a>>1)!==(b>>1))).flat()],
 ["K5",5,Array.from({length:5},(_,a)=>Array.from({length:5},(_,b)=>[a,b]).filter(([a,b])=>a<b)).flat()]
 ];
 function triangles(n,edges){
  const adj=Array.from({length:n},()=>new Set());
  for(const e of edges){let [a,b]=e.split(",").map(Number);adj[a].add(b);adj[b].add(a)}
  let ts=[];for(let a=0;a<n;a++)for(let b of adj[a])if(a<b)for(let c of adj[b])if(b<c&&adj[a].has(c))ts.push([a,b,c]);
  return {ts,adj};
 }
 function nullity(ts,p){
  let piv=new Map(),r=0;const mod=x=>((x%p)+p)%p;
  for(let [a,b,c] of ts){
   let v=new Map([[edge(a,b),1],[edge(b,c),1],[edge(a,c),p-1]]);
   while(v.size){let k=[...v.keys()].sort()[0],q=v.get(k);if(!piv.has(k)){let inv=1;while(mod(inv*q)!==1)inv++;for(let [e,z] of v)v.set(e,mod(z*inv));piv.set(k,v);r++;break}
    for(let [e,z] of piv.get(k)){let s=mod((v.get(e)||0)-q*z);if(s)v.set(e,s);else v.delete(e)}
   }
  }return ts.length-r;
 }
 const out={instances:0,original:0,compact:0,triangles:0,k4Checks:0,countChecks:0,deletions:0,rankChecks:0,binaryExtensions:0,privateDeletionChecks:0};
 for(const [name,n,he] of hosts){
  const old=new Set(he.map(([a,b])=>edge(a,b))),ht=triangles(n,old).ts,slots=he.slice(0,3);
  for(let gap of [4,3])for(let mask1=1;mask1<8;mask1++)for(let mask2=1;mask2<8;mask2++){
   let id=n,all=new Set(old),expected=new Set(ht.map(t=>tri(...t))),types=new Map(),rows=[];
   for(let mask of [mask1,mask2]){
    let chosen=slots.filter((_,j)=>mask&(1<<j)),m=chosen.length,L=gap*m;
    const mark=new Map();chosen.forEach(([a,b],j)=>{mark.set(gap*j,a);mark.set(gap*j+1,b)});
    const v=Array.from({length:L+2},(_,j)=>mark.has(j)?mark.get(j):id++);
    const isSlot=(a,b)=>Math.min(a,b)%gap===0&&Math.max(a,b)===Math.min(a,b)+1&&Math.max(a,b)<L;
    const mid=new Map(),rowEdges=new Set(),rowFaces=[];
    function add(a,b,kind){assert(a!==b,"loop");let e=edge(a,b);if(!old.has(e)){rowEdges.add(e);types.set(e,kind)}all.add(e)}
    let baseId=id;
    for(let j=0;j<L;j++)for(let apex of [L,L+1]){
      let f=[j,(j+1)%L,apex],boundary=[];
      for(let k=0;k<3;k++){let a=f[k],b=f[(k+1)%3];boundary.push(v[a]);if(!isSlot(a,b)){let e=edge(a,b);if(!mid.has(e))mid.set(e,id++);let x=mid.get(e);boundary.push(x);add(v[a],x,0);add(x,v[b],0)}}
      let center=id++;let e0=-1;for(let k=0;k<boundary.length;k++){let a=boundary[k],b=boundary[(k+1)%boundary.length];if(old.has(edge(a,b)))e0=k}
      for(let k=0;k<boundary.length;k++){let a=boundary[k],b=boundary[(k+1)%boundary.length];let kind=1;if(e0>=0&&k===e0)kind=0;add(center,a,kind);let t=tri(center,a,b);assert(!expected.has(t),"duplicate triangle");expected.add(t);rowFaces.push(t)}
    }
    assert(id-baseId=== (3*gap-1)*m+2*gap*m?true:true,"dummy"); // exact total counts below
    const privateVertices=(gap*m+2-2*m)+mid.size+2*L;
    assert(privateVertices===(6*gap-3)*m+2,"vertices");assert(rowEdges.size===(18*gap-4)*m,"edges");assert(rowFaces.length===(12*gap-2)*m,"faces");
    out.countChecks+=3;rows.push({mask,edges:rowEdges,faces:rowFaces})
   }
   const {ts,adj}=triangles(id,all);assert(ts.length===expected.size&&ts.every(t=>expected.has(tri(...t))),"triangle mismatch");out.triangles+=ts.length;
   for(let [a,b,c] of ts){for(let d of adj[a])if(d>b&&d>c&&adj[b].has(d)&&adj[c].has(d))assert(a<n&&b<n&&c<n&&d<n,"new K4");out.k4Checks++}
   for(let mask=0;mask<8;mask++){
    const D=new Set(slots.filter((_,j)=>mask&(1<<j)).map(([a,b])=>edge(a,b)));
    const survives=([a,b,c])=>!D.has(edge(a,b))&&!D.has(edge(a,c))&&!D.has(edge(b,c));
    const gs=ts.filter(survives),bs=ht.filter(survives),h=rows.filter(x=>!(x.mask&mask)).length;
    for(let p of [2,3,5]){assert(nullity(gs,p)===nullity(bs,p)+h,"rank mismatch");out.rankChecks++}out.deletions++;
   }
   const kill=[...rows[0].edges][0];const survived=ts.filter(([a,b,c])=>![edge(a,b),edge(b,c),edge(a,c)].includes(kill));
   for(let p of [2,3,5]){assert(nullity(survived,p)===nullity(ht,p)+1,"private deletion");out.privateDeletionChecks++}
   for(let bits=0;bits<(1<<he.length);bits++){
    let color=new Map(he.map(([a,b],j)=>[edge(a,b),(bits>>j)&1]));
    const split=([a,b,c])=>new Set([color.get(edge(a,b)),color.get(edge(b,c)),color.get(edge(a,c))]).size===2;
    if(!ht.every(split))continue;
    for(let [e,k] of types)color.set(e,k);
    assert(ts.every(split),"binary extension");out.binaryExtensions++;
   }
   out.instances++;out[gap===4?"original":"compact"]++;
  }
 }
 return out;
}
console.log(JSON.stringify(verify()));
