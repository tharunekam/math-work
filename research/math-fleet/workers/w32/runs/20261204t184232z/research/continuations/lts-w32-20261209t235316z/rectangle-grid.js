function experiment(){
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], add=([a,b],[c,d])=>[a+c,b+d], N=([a,b])=>a*a+b*b, key=a=>a.join(","), positive=([x,y])=>x>0n||x===0n&&y>0n, assert=(v,m)=>{if(!v)throw Error(m)}, div=([x,y],[a,b])=>(x*a+y*b)%(a*a+b*b)===0n&&(y*a-x*b)%(a*a+b*b)===0n;
const gauss=p=>{for(let a=1;a*a<p;a++){let b=Math.sqrt(p-a*a);if(Number.isInteger(b))return [BigInt(a),BigInt(b)]}throw Error("not split")};
const prime=p=>{for(let i=2;i*i<=p;i++)if(p%i===0)return false;return p>1};
const next=(start,k)=>{let a=[];for(let p=start;p<start+10000&&a.length<k;p++)if(p%4===1&&prime(p))a.push(p);return a};
const cmp=(a,b)=>N(a)<N(b)?-1:N(a)>N(b)?1:key(a).localeCompare(key(b));
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
let results=[];
for(let k of [3,5,8,10]){
 const lo=next(5,k),hi=next(1000,k),ps=lo.concat(hi),gs=ps.map(gauss),q=ps.reduce((a,b)=>a*BigInt(b),1n);
 const productExcept=idx=>gs.reduce((a,b,i)=>idx.includes(i)?a:mul(a,b),[1n,0n]);
 const pools=gs.map((g,i)=>{let h=productExcept([i]),pool=[];for(let x=-3;x<=3;x++)for(let y=-3;y<=3;y++){let a=mul(h,[BigInt(x),BigInt(y)]);if(positive(a)&&!div(a,g))pool.push(a)}return pool.sort(cmp)});
 for(let r of [1,2]){
 let A=[],rows=pools.slice(0,k).map(a=>a.slice(0,r)),cols=pools.slice(k).map(a=>a.slice(0,r)),types=[];
 for(let i=0;i<k;i++)for(let j=0;j<k;j++){let t=[];for(let a of rows[i])for(let b of cols[j])t.push(add(a,b));types.push({i,j,t});A.push(...t)}
 let cap=A.reduce((m,a)=>N(a)>m?N(a):m,0n);assert(cap<q,"subperiod");
 let control=[];for(let {i,j} of types){let g=productExcept([i,k+j]),pool=[];for(let x=-60;x<=60;x++)for(let y=-60;y<=60;y++){let a=mul(g,[BigInt(x),BigInt(y)]);if(positive(a)&&N(a)<=cap&&!div(a,gs[i])&&!div(a,gs[k+j]))pool.push(a)}pool.sort(cmp);assert(pool.length>=r*r,"control");control.push(...pool.slice(0,r*r))}
 function audit(arr){
 let n=arr.length,D=new Set(),V=new Set(),clean=new Map(),local=new Set(),cleanEdges=0,diag=0,off=0,primitive=0n,cleanVec=new Map();
 assert(new Set(arr.map(key)).size===n&&arr.every(positive),"disjoint");
 let ids=arr.map((a,h)=>{let t=types[Math.floor(h/(r*r))];assert(gs.every((g,i)=>div(a,g)===(i!==t.i&&i!==k+t.j)),"type");return t});
 for(let i=0;i<n;i++)for(let j=i;j<n;j++){
 let a=ids[i],b=ids[j],v=add(arr[i],arr[j]),z=N(v),id1=Math.floor(i/(r*r)),id2=Math.floor(j/(r*r)),t=id1+","+id2;
 D.add(z);V.add(key(v));primitive=gcd(primitive,z);
 let om=[a.i,b.i,k+a.j,k+b.j];assert(gs.every((g,l)=>om.includes(l)||div(v,g)),"coverage");
 if(!ps.every((p,l)=>(z%BigInt(p)!==0n)===om.includes(l)))continue;
 cleanEdges+=i===j?1:2;
 let s=z.toString(),vt=key(v);if(!clean.has(s))clean.set(s,new Set());clean.get(s).add(t);if(!cleanVec.has(vt))cleanVec.set(vt,new Set());cleanVec.get(vt).add(t);
 let lk=t+":"+s;if(!local.has(lk)){local.add(lk);if(a.i===b.i||a.j===b.j)diag++;else off++}
 }
 assert([...clean.values()].every(s=>s.size<=2),"rectangle");
 return {K:D.size,V:V.size,n,primitive:primitive.toString(),cleanEdges,clean:clean.size,cleanLocal:local.size,cleanCross:[...clean.values()].filter(s=>s.size===2).length,cleanVectorCross:[...cleanVec.values()].filter(s=>s.size===2).length,bound:diag+Math.ceil(off/2),maxNorm:arr.reduce((m,a)=>N(a)>m?N(a):m,0n).toString()}
 }
 let base=audit(control),best=audit(A);
 results.push({k,r,lo,hi,q:q.toString(),cap:cap.toString(),mass:ps.reduce((s,p)=>s+Math.log(p)/p,0),base,best,rows:rows.map(t=>t.map(a=>a.map(String))),cols:cols.map(t=>t.map(a=>a.map(String))),A:A.map(a=>a.map(String)),control:control.map(a=>a.map(String))})
 }
}
return results;
}
console.log(JSON.stringify(experiment(),null,2));
