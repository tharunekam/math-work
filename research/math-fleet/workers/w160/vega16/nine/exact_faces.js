/* Enumerate the exact homogeneous vertices by intersecting adjacent positive
 * and negative vertices with each independent-set hyperplane. Two distinct
 * vertices share an edge exactly when their common active constraints have
 * no third vertex. The cone coordinates are reduced by their integer gcd.
 * Triangulation recursively cones each opposite facet to the first vertex.
 * This independent triangulation contains 178 cells and is separate from the
 * 190-cell, Farkas-certified router. Run with Node.js. */
function exactFaces(){
 const n=9,edges=[[0,6],[0,7],[0,8],[1,5],[1,7],[1,8],[2,4],[2,6],[2,8],[3,4],[3,5],[3,8],[4,7],[5,6]],base=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>Number(i===j)));
 const max=Array.from({length:512},(_,i)=>i).filter(m=>!edges.some(([i,j])=>(m>>i&1)&&(m>>j&1))).filter((m,_,a)=>!a.some(t=>m!==t&&(m&t)===m));
 const C=base.concat(max.map(m=>base.map((_,i)=>2-5*(m>>i&1))));
 const dot=(c,v)=>c.reduce((a,z,i)=>a+z*v[i],0),gcd=(a,b)=>b?gcd(b,a%b):a;
 const canon=v=>{const d=v.reduce(gcd,0);return v.map(x=>x/d)};
 let vertices=base,used=base.slice();
 for(const c of C.slice(9)){
  const d=vertices.map(v=>dot(c,v)),pos=vertices.map((_,i)=>i).filter(i=>d[i]>0),neg=vertices.map((_,i)=>i).filter(i=>d[i]<0),acts=vertices.map(v=>used.map((f,i)=>dot(f,v)===0?i:-1).filter(x=>x>=0)),next=vertices.filter((_,i)=>d[i]>=0);
  for(const i of pos)for(const j of neg){const common=acts[i].filter(x=>acts[j].includes(x));if(acts.some((a,k)=>k!==i&&k!==j&&common.every(x=>a.includes(x))))continue;next.push(canon(vertices[i].map((x,k)=>d[i]*vertices[j][k]-d[j]*x)))}
  vertices=Array.from(new Map(next.map(v=>[v.join(','),v])).values());used.push(c);
 }
 const V=vertices.map(v=>{const den=v.reduce((a,x)=>a+x,0);const z=v.map(x=>30*x/den);if(z.some(x=>!Number.isSafeInteger(x)))throw Error('nonintegral');return z;}).sort((a,b)=>{for(let i=0;i<n;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;});
 const act=C.map(c=>V.map((v,i)=>dot(c,v)===0?i:-1).filter(i=>i>=0)),cache=new Map();
 function triang(F,dim){const key=F.join(',');if(cache.has(key))return cache.get(key);if(F.length===dim+1)return [F];const apex=F[0],subs=Array.from(new Map(act.map(v=>{const l=F.filter(i=>v.includes(i));return [l.join(','),l]})).values()).filter(k=>k.length>0&&k.length<F.length);
 const fs=subs.filter(k=>!k.includes(apex)&&!subs.some(l=>l.length>k.length&&k.every(i=>l.includes(i))));const tri=fs.flatMap(S=>triang(S,dim-1).map(t=>[apex,...t]));cache.set(key,tri);return tri}
 const simplices=triang(V.map((_,i)=>i),8);return {base:C,vertices_deci_thirds:V,simplices};
}
const packet=exactFaces()
if(packet.vertices_deci_thirds.length!==38||packet.simplices.length!==178)throw Error("unexpected polytope size")
process.stdout.write(JSON.stringify(packet)+"\n")
