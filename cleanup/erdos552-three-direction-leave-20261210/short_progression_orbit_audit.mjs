// Prime-field orbit collision and full repair audit, generation 35.
const assert = (x,msg) => {if(!x) throw Error(msg)};
const mod = (x,p) => ((x%p)+p)%p;
const out={primes:0,progressions:0,scaledSets:0,orbitChecks:0,graphs:0,vertices:0,wedges:0,sharpChecks:0};
for(let p=7;p<=1000;p+=2){
 if(p%6!==1||Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(d=>p%d===0))continue;
 out.primes++;
 const w=Array.from({length:p-1},(_,i)=>i+1).find(x=>mod(x*x-x+1,p)===0);
 const squares=new Set(Array.from({length:p-1},(_,i)=>mod((i+1)**2,p)));
 const alpha=Array.from({length:p-1},(_,i)=>i+1).find(x=>!squares.has(x));
 const inv2=(p+1)/2;
 for(let L=0;3*L*L<p;L++){
  out.progressions++;
  const results=[];
  for(const a of [1,alpha]){
   const D=Array.from({length:L+1},(_,i)=>mod(a*(i-L*inv2),p));
   const S=new Set(D.flatMap(x=>D.map(y=>mod(x-y,p))));S.delete(0);
   const good=b=>!S.has(mod(-b*b,p));
   const B=(p-1-Array.from({length:p-1},(_,i)=>i+1).filter(good).length)/2;
   const seen=new Set(), pairs=[];
   for(let b=1;b<p;b++){
    if(seen.has(b))continue;
    const cycle=Array.from({length:6},(_,i)=>{let c=b;for(let j=0;j<i;j++)c=mod(c*w,p);return c});
    cycle.forEach(c=>seen.add(c));
    const bad=cycle.map(c=>!good(c));
    const nb=bad.filter(Boolean).length;
    assert(nb===0||nb===2,"orbit collision");
    assert(bad.every((x,i)=>x===bad[(i+3)%6]),"antipodal");
    if(nb===0)for(let i=0;i<6;i+=2)pairs.push([cycle[i],cycle[i+1]]);
    else {const j=bad.findIndex(Boolean);pairs.push([cycle[(j+1)%6],cycle[(j+2)%6]],[cycle[(j+4)%6],cycle[(j+5)%6]])}
    out.orbitChecks++;
   }
   assert(2*pairs.length===p-1-2*B,"exact matching capacity");
   for(const [b,c] of pairs)assert(good(b)&&good(c)&&mod(b*b+c*c-b*c,p)===0,"valid pair");
   results.push({D,B,pairs});out.scaledSets++;
  }
  const {D,B,pairs}=results.sort((a,b)=>a.B-b.B)[0];
  assert(B<=L,"scaling budget");
  if(p%4===3){assert(B===L,"sharp prime bound");out.sharpChecks++}
  if(p>31)continue;
  const k=2*pairs.length,labels=[0,...pairs.flat()],dset=new Set(D);
  const index=new Map(), vs=[];
  for(const b of labels)for(let x=0;x<p;x++)if(b!==0||!dset.has(x)){index.set(b*p+x,vs.length);vs.push([b,x])}
  const adj=vs.map(()=>new Set());
  const edge=(b,x,c,y,add)=>{let i=index.get(b*p+x),j=index.get(c*p+y);assert(i!==undefined&&j!==undefined&&i!==j,"endpoints");if(add){assert(!adj[i].has(j),"new edge");adj[i].add(j);adj[j].add(i)}else{assert(adj[i].has(j)&&adj[j].has(i),"old edge");adj[i].delete(j);adj[j].delete(i)}};
  for(let i=0;i<vs.length;i++){const [b,x]=vs[i];for(const c of labels)if(c>b){const y=mod(b*c-x,p);if(index.has(c*p+y))edge(b,x,c,y,true)}}
  for(const b of labels.slice(1))for(const z of D)edge(b,mod(-z,p),b,mod(b*b+z,p),true);
  for(const [b,c] of pairs)for(const z of D)edge(b,mod(b*b+z,p),c,mod(c*c-z,p),false);
  const wedges=new Set(),n=vs.length;
  assert(n===(k+1)*p-D.length,"order");
  for(const ns of adj){assert(ns.size===k,"degree");const a=[...ns];for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++){const x=Math.min(a[i],a[j])*n+Math.max(a[i],a[j]);assert(!wedges.has(x),"quadrilateral");wedges.add(x)}}
  out.graphs++;out.vertices+=n;out.wedges+=wedges.size;
 }
}
console.log(JSON.stringify(out,null,2));
