// Usage: node replay.js (from this directory)
const fs=require('fs');
function replay(d){
 const ok=(b,msg)=>{if(!b)throw Error(msg)},abs=x=>x<0n?-x:x, norm=(x,y)=>((2n*x-y)**2n+3n*y*y)/4n, mul=(x,y,u,v)=>[x*u-y*v,(x-y)*v+y*u],conj=([x,y])=>[x-y,-y],det=([x,y],[u,v])=>x*v-y*u;
 const gcd=(a,b)=>{while(b){let c=a%b;a=b;b=c}return abs(a)};
 function fac(p){for(let x=1n;x*x<=4n*p+10n;x++)for(let y=1n;y*y<=4n*p+10n;y++)if(norm(x,y)===p)return [x,y];throw Error("no factor")}
 function gen(ps){let g=[1n,0n];for(let p of ps)g=mul(...g,...fac(BigInt(p)));return g}
 let counts=[],edges=0,wrapRows=0,primitive=0;
 for(let type=0;type<2;type++)for(let row of d[type].rows){
  let p=BigInt(row.p),q=BigInt(row.q),P=p*q,alpha=type===0?gen(row.ps):[BigInt(row.x),1n],beta=type===0?gen(row.qs):[BigInt(row.x*row.k0+1),BigInt(row.k0)];
  ok(norm(...alpha)===p&&norm(...beta)===q,"generator norm");
  let tags=[[alpha,beta],[alpha,conj(beta)]], ds=tags.map(t=>abs(det(...t))),hi=ds[0]>=ds[1]?0:1,D=ds[hi];ok(3n*D*D>= (p>q?p:q),"high determinant");
  let cells=tags.map(([a,b],h)=>row.masks[h].map(([i,j])=>{i=BigInt(i);j=BigInt(j);let [u,v]=mul(...a,...b);return {z:[u+a[0]*q*i+b[0]*p*j,v+a[1]*q*i+b[1]*p*j],i,j}}));
  cells.push(cells[1].map(v=>({...v,z:conj(v.z)})),cells[0].map(v=>({...v,z:conj(v.z)})));
  const all=cells.flat(),R2=all.reduce((m,v)=>norm(...v.z)>m?norm(...v.z):m,0n);
  ok(String(R2)===String(row.radius2),"radius");ok(R2<P*P,"subperiod");ok(new Set(all.map(v=>v.z.join(","))).size===all.length,"distinct");
  let L=new Set(),labelCount=[new Set(),new Set()],maxM=0;
  for(let [i,j,common,other,idx] of [[0,1,p,q,"j"],[0,2,q,p,"i"],[3,1,q,p,"i"],[3,2,p,q,"j"]]){
   for(const a of cells[i])for(const b of cells[j]){
    let k=norm(a.z[0]-b.z[0],a.z[1]-b.z[1]);ok(gcd(k,P)===common,"exact support");L.add(k);labelCount[common===p?0:1].add(k);edges++;
   }
   for(let [u,w] of [[i,j],[j,i]]) {
    let r=new Map();for(let v of cells[w]){let key=(v[idx]%other+other)%other;if(!r.has(key))r.set(key,new Set());r.get(key).add(v[idx])}
    let M=Math.max(...[...r.values()].map(s=>s.size));maxM=Math.max(maxM,M);
    let col=(w===0||w===3)?0:1;
    if(col===hi)ok(M<=4,"universal wrap cap");
    for(const pin of cells[u]){
      let f=new Map();for(const target of cells[w]){
        let k=norm(pin.z[0]-target.z[0],pin.z[1]-target.z[1]);f.set(k,(f.get(k)||0)+1)
      }
      ok(Math.max(...f.values())<=2*M,"pinned cap");
    }
   }
  }
  ok(L.size===row.palette,"palette");ok([...L].reduce(gcd,0n)===1n,"primitive");primitive++;
  ok(labelCount[0].size+labelCount[1].size===L.size,"disjoint supports");ok(16*L.size>=row.n,"linear lower bound");
  if(maxM>1)wrapRows++;
  counts.push({type,p:String(p),q:String(q),n:row.n,mode:row.mode??"wrapped",palette:L.size,radius2:String(R2),maxM,highDet:String(D),supportLabels:labelCount.map(s=>s.size)});
 }
 return {complete_mixed_edges:edges,configurations:counts.length,primitive,wrapRows,counts};
}
console.log(JSON.stringify(replay(['correlated-cells.json','wrapped-cells.json'].map(p=>JSON.parse(fs.readFileSync(p,'utf8')))),null,2));
