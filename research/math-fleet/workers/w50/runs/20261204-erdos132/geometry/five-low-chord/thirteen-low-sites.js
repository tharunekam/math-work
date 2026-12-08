'use strict';
function thirteenLowSites(B,makeGraph,globalGrade) {
 const low=B.sites.filter((q,i)=>i<5||q.fresh<=2),graph=makeGraph(B,low.map(q=>q.iv),5),sets=[],used=new Set();
 function visit(v,h,start){if(v.length===13){sets.push(v);v.forEach(j=>used.add(j));return;}
  for(let i=start;i<low.length&&v.length+low.length-i>=13;i++){const p=new Set(h);for(const j of v){p.add(graph.edge[i][j]);if(p.size>8)break;}if(p.size<=8)visit([...v,i],p,i+1);}
 }visit(graph.base,graph.init,graph.base.length);
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){const x=a%b;a=b;b=x;}return a;}, coords=new Map();
 let den=1n;for(const i of used){const q=low[i];if(B.K.d!==1)throw Error('unexpected nonhexagonal large bank');
  let r=0n;if(q.b.some(a=>a[0])){while((r+1n)**2n<=q.d[0])r++;if(r*r!==q.d[0])throw Error('irrational thirteen-site bank');}
  const a=q.a.map((x,k)=>x[0]+q.b[k][0]*r),d=q.den[0],g=gcd(gcd(a[0],a[1]),d);const h=d<0n?-g:g;
  coords.set(i,{a:a.map(x=>x/h),d:d/h});den=den/gcd(den,d/h)*(d/h);
 }
 for(const [i,q] of coords)coords.set(i,q.a.map(x=>x*(den/q.d)));
 const dist=(a,b)=>(a[0]-b[0])**2n+3n*(a[1]-b[1])**2n,palettes=new Map();
 for(const v of sets){const h=[...new Set(v.flatMap((i,n)=>v.slice(0,n).map(j=>dist(coords.get(i),coords.get(j)))))].sort((a,b)=>a<b?-1:a>b?1:0);
  if(h.length>8)continue;if(h.length<7||h.includes(0n))throw Error('insufficient known colors');const tag=h.join(',');if(!palettes.has(tag))palettes.set(tag,{h,count:0});palettes.get(tag).count++;
 }
 const results=[];
 for(const {h:L,count} of palettes.values()){
  const P=Array.from({length:5},(_,i)=>coords.get(i)),frames=[];
  for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)for(let l=j+1;l<5;l++){const e=P[j].map((x,s)=>x-P[i][s]),f=P[l].map((x,s)=>x-P[i][s]),d=6n*(e[0]*f[1]-e[1]*f[0]);frames.push({i,e,f,d});}
  const D=frames.reduce((a,v)=>a/gcd(a,v.d)*(v.d<0n?-v.d:v.d),1n),L2=L.map(v=>v*D*D),pins=P.map(q=>q.map(x=>x*D)),all=pins.slice(),seen=new Set(all.map(q=>q.join(',')));
  function take(q){const tag=q.join(',');if(seen.has(tag))return;const hs=new Set(L2);
   for(const p of pins){const d=dist(p,q);if(d===0n)return;hs.add(d);if(hs.size>8)return;}seen.add(tag);all.push(q);}
  take([0n,0n]);
  for(const fr of (L.length===8?frames.slice(0,1):frames)){const H=D/fr.d;for(const a of L)for(const b of L)for(const c of L){
    const v=a-b,w=a-c,q=[3n*H*(fr.f[1]*v-fr.e[1]*w),H*(fr.e[0]*w-fr.f[0]*v)];
    if(dist(q,pins[fr.i])===a*D*D)take(q);}}
  const ids=new Map(),id=x=>{if(!ids.has(x))ids.set(x,ids.size);return ids.get(x);},known=new Set(L2.map(id)),zero=id(0n);
  const edge=all.map((p,i)=>all.slice(0,i).map(q=>id(dist(p,q))));
  results.push({palette:L.map(String),bankSets:count,sites:all.length,...globalGrade(edge,known,zero,5)});
 }
 return {sets:sets.length,union:used.size,den:String(den),results};
}
module.exports={thirteenLowSites};
