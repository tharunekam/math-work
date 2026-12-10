function experiment(){
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],add=([a,b],[c,d])=>[a+c,b+d],N=([a,b])=>a*a+b*b,K=a=>a.join(","),pos=([a,b])=>a>0n||a===0n&&b>0n,div=([x,y],[a,b])=>(x*a+y*b)%(a*a+b*b)===0n&&(y*a-x*b)%(a*a+b*b)===0n, assert=(v,m)=>{if(!v)throw Error(m)},gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
const prime=p=>{for(let i=2;i*i<=p;i++)if(p%i===0)return false;return p>1},block=(start,k)=>{let a=[];for(let p=start;a.length<k;p++)if(p%4===1&&prime(p))a.push(p);return a},gauss=p=>{for(let a=1;a*a<p;a++){let b=Math.sqrt(p-a*a);if(Number.isInteger(b))return [BigInt(a),BigInt(b)]}throw Error("gauss")};
const cmp=(a,b)=>N(a)<N(b)?-1:N(a)>N(b)?1:K(a).localeCompare(K(b));
const configurations=[];
for(const [b,k,r] of [[3,2,1],[4,2,1],[5,2,1],[6,2,1],[7,2,1],[3,3,1],[4,3,1],[5,3,1],[3,3,2],[4,3,2],[6,2,2],[7,2,2]]){
 const blocks=Array.from({length:b},(_,j)=>block([29,101,401,1601,6401,25601,102401][j],k)),ps=blocks.flat(),gs=ps.map(gauss),q=ps.reduce((a,p)=>a*BigInt(p),1n);
 const except=ix=>gs.reduce((a,g,i)=>ix.includes(i)?a:mul(a,g),[1n,0n]);const units=[[1n,0n],[0n,1n],[-1n,0n],[0n,-1n]];
 const reps=gs.map((g,i)=>{let h=except([i]);let t=units.map(u=>mul(h,u)).filter(pos).sort((a,b)=>a[0]>b[0]?-1:a[0]<b[0]?1:0)[0];return t});
 // Make first slot parity differ from neighboring slots, while remaining in open half-plane.
 if((reps[0][0]&1n)===(reps[1][0]&1n)){const h=reps[0];reps[0]=units.map(u=>mul(h,u)).find(t=>pos(t)&&((t[0]&1n)!==(h[0]&1n)))}
 const types=[];function recurse(t){if(t.length===b){types.push(t);return}for(let i=0;i<k;i++)recurse([...t,t.length*k+i])}recurse([]);
 const A=[],ids=[];for(let t of types)for(let a=1;a<=r;a++){let z=t.reduce((s,j,i)=>add(s,mul(reps[j],[BigInt(i===0?a:1),0n])),[0n,0n]);A.push(z);ids.push(t)}
 const cap=A.reduce((m,a)=>N(a)>m?N(a):m,0n);
 const witness=A.findIndex(a=>N(a)===cap);let C=[];for(let t of types){let g=except(t),pool=[];for(let x=-8;x<=8;x++)for(let y=-8;y<=8;y++){let a=mul(g,[BigInt(x),BigInt(y)]);if(pos(a)&&N(a)<=cap&&t.every(i=>!div(a,gs[i])))pool.push(a)}pool.sort(cmp);assert(pool.length>=r,"control pool");C.push(...pool.slice(0,r))}
 C[witness]=A[witness];assert(new Set(C.map(K)).size===C.length,"control duplicate");
 function audit(arr){let norms=new Map(),vectors=new Set(),profiles=new Set(),cleanProfiles=new Set(),cleanLabels=new Set(),hist={},ordered=0,cleanEdges=0,primitive=0n,maxFiber=0,cleanVectorProfiles=new Map();
 const n=arr.length;assert(arr.every(pos)&&new Set(arr.map(K)).size===n,"disjoint");for(let i=0;i<n;i++)assert(gs.every((g,l)=>div(arr[i],g)===!ids[i].includes(l)),"exact type");
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){let a=arr[i],d=arr[j],v=add(a,d),z=N(v),u=new Set([...ids[i],...ids[j]]);assert(z>0n&&gs.every((g,l)=>u.has(l)||div(v,g)),"edge");let profile=ids[i].map((x,l)=>[x,ids[j][l]].sort((a,b)=>a-b).join(":")).join(",");profiles.add(profile);vectors.add(K(v));primitive=gcd(primitive,z);ordered++;let missing=ps.map((p,l)=>z%BigInt(p)!==0n?l:-1).filter(l=>l>=0),s=missing.length;assert(missing.every(l=>u.has(l)),"missing");let m=Array(b).fill(0);for(let l of missing)m[Math.floor(l/k)]++;let capType=m.reduce((a,c)=>a*(c===0?k*k:c===1?2*k-1:2),1)*r*r;
 if(!norms.has(z))norms.set(z,{count:0,capType,profiles:new Set()});let cell=norms.get(z);cell.count++;cell.profiles.add(profile);
 if(missing.length===u.size){cleanEdges++;cleanProfiles.add(profile);cleanLabels.add(z);if(!cleanVectorProfiles.has(z))cleanVectorProfiles.set(z,new Set());cleanVectorProfiles.get(z).add(profile)}
 }
 for(let [z,v] of norms){assert(v.count<=v.capType,"capacity");maxFiber=Math.max(maxFiber,v.count);let s=ps.filter(p=>z%BigInt(p)!==0n).length;hist[s]=(hist[s]??0)+1}
 assert([...cleanVectorProfiles.values()].every(s=>s.size===1),"clean profile");assert(cleanLabels.size>=cleanProfiles.size,"clean bound");
 return {n,K:norms.size,V:vectors.size,profiles:profiles.size,cleanProfiles:cleanProfiles.size,cleanLabels:cleanLabels.size,cleanEdges,ordered,primitive:String(primitive),maxFiber,hist,maxNorm:String(arr.reduce((m,a)=>N(a)>m?N(a):m,0n))}
 }
 let base=audit(C),best=audit(A);assert(base.maxNorm===best.maxNorm,"equal radius");let expected=(k*(k+1)/2)**(b-1)*(r===1?k*(k+1)/2:3*k+4*k*(k-1)/2);assert(best.V===expected,"exact vector formula");
 configurations.push({b,k,r,blocks,q:String(q),cap:String(cap),subperiod:4n*cap<q,mass:ps.reduce((s,p)=>s+Math.log(p)/p,0),witness,base,best,expected,reps:reps.map(a=>a.map(String)),types,ids,A:A.map(a=>a.map(String)),control:C.map(a=>a.map(String))})
}
return configurations
}
console.log(JSON.stringify(experiment(),null,2));
