function experiment(){
const mod=(a,p)=>(a%p+p)%p,add=([a,b],[c,d])=>[a+c,b+d],sub=([a,b],[c,d])=>[a-c,b-d],mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],norm=([a,b])=>a*a+b*b,conj=([a,b])=>[a,-b],gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a},round=(a,b)=>a>=0n?(a+b/2n)/b:-((-a+b/2n)/b);
const inv=(a,p)=>{let b=p,x=1n,y=0n;while(b){let q=a/b;[a,b]=[b,a%b];[x,y]=[y,x-q*y]}if(a!==1n)throw Error("inv");return mod(x,p)};
const factor=p=>{for(let a=1n;a*a<p;a++)for(let b=1n;a*a+b*b<=p;b++)if(a*a+b*b===p)return [a,b];throw Error("prime")};
const cmp=(a,b)=>norm(a)<norm(b)?-1:norm(a)>norm(b)?1:a[0]<b[0]?-1:a[0]>b[0]?1:a[1]<b[1]?-1:a[1]>b[1]?1:0;
const block=k=>Array.from({length:2**k},(_,i)=>Array.from({length:k},(_,j)=>(i>>j)&1)).filter(t=>t.reduce((a,b)=>a+b,0)%2===0);
const inc=(m,k,v=1)=>m.set(k,(m.get(k)||0)+v);
let results=[];
for(const primes of [[5,13,17,29,37,41,53,61],[5,13,17,101,109,113,137,149],[5,13,17,1009,1013,1021,1033,1049]]){
const ps=primes.map(BigInt),gs=ps.map(factor),G=gs.reduce(mul,[1n,0n]),P=norm(G),rs=gs.map(([a,b],i)=>mod(-a*inv(b,ps[i]),ps[i]));
const tags=block(3).flatMap(a=>block(5).map(b=>a.concat(b)));
const H=new Map();for(const a of tags)for(const b of tags)inc(H,a.map((x,i)=>x-b[i]).join(","));
for(const q of [1,2,4]){
let A=[],B=[];
for(const tag of tags){
let x=mod(tag.reduce((s,v,i)=>{let Q=P/ps[i];return s+BigInt(v)*Q*inv(Q%ps[i],ps[i])},0n),P);
let z=[x,0n];z=sub(z,mul(G,mul(z,conj(G)).map(v=>round(v,P))));
let pool=[];for(let i=-4n;i<=4n;i++)for(let j=-4n;j<=4n;j++)pool.push(add(z,mul(G,[i,j])));pool.sort(cmp);
for(let i=0;i<q;i++){A.push({z:pool[2*i],tag});B.push({z:pool[2*i+1],tag});}
}
if(new Set([...A,...B].map(a=>String(a.z))).size!==A.length+B.length)throw Error("disjoint");
let hist=new Map(),vec=new Map(),groups=new Map(),Dcounts=new Map(),X=0n,primitive=0n;
for(const a of A)for(const b of B){
let v=sub(a.z,b.z),t=norm(v),delta=a.tag.map((x,i)=>x-b.tag[i]),d=ps.reduce((s,p,i)=>delta[i]===0?s*p:s,1n);
if(!delta.slice(0,3).includes(0)||!delta.slice(3).includes(0)||t===0n||t%d!==0n||ps.some((p,i)=>mod(v[0]+rs[i]*v[1],p)!==mod(BigInt(delta[i]),p)))throw Error("tags");
inc(hist,t);inc(vec,String(v));inc(Dcounts,d);X=X>t?X:t;primitive=gcd(primitive,t);
let key=d+";"+t;if(!groups.has(key))groups.set(key,{d,t,first:v,vs:new Set(),sq:new Set(),signs:new Set(),count:0});
let g=groups.get(key),w=g.first,V=mul(v,v),W=mul(w,w);
if(norm(sub(V,W))%(P*P)!==0n)throw Error("square CRT");
g.vs.add(String(v));g.sq.add(String(V));g.signs.add(String(delta));g.count++;
}
let collapsed=0,largest=0,singleton=0,forced=0,capSum=0,capByNorm=new Map(),crossSign=0;
for(const g of groups.values()){
let z=ps.filter(p=>g.d%p===0n).length,U=P>2n*g.t?1n:(7n*g.t/P>1n?7n*g.t/P:1n),cap=2n*U*BigInt(q*2**z);
if(BigInt(g.sq.size)>U||g.vs.size>2*g.sq.size||BigInt(g.count)>cap)throw Error("group cap");
if(g.sq.size===1)singleton++;if(P>2n*g.t)forced++;
if(g.signs.size>1)crossSign++;collapsed+=g.vs.size-g.sq.size;largest=Math.max(largest,g.sq.size);capSum+=Number(cap);inc(capByNorm,g.t,Number(cap));
}
// independent second pass: derive residues from coordinates, use dot product norm and (v-w)(v+w) identity rather than squaring coordinates.
let checkH=new Map(),checkG=new Map();
for(const b of B)for(const a of A){
let v=[a.z[0]-b.z[0],a.z[1]-b.z[1]],t=norm(a.z)+norm(b.z)-2n*(a.z[0]*b.z[0]+a.z[1]*b.z[1]),d=ps.reduce((s,p,i)=>mod(v[0]+rs[i]*v[1],p)===0n?s*p:s,1n);
inc(checkH,t);let key=d+";"+t;if(!checkG.has(key))checkG.set(key,{w:v,vs:new Set(),count:0});
let g=checkG.get(key);if(norm(sub(v,g.w))*norm(add(v,g.w))%(P*P)!==0n)throw Error("product CRT");g.vs.add(String(v));g.count++;
}
if(checkH.size!==hist.size||[...hist].some(([t,c])=>checkH.get(t)!==c)||checkG.size!==groups.size||[...groups].some(([k,g])=>checkG.get(k).count!==g.count||checkG.get(k).vs.size!==g.vs.size))throw Error("independent recount");
let n=A.length;let energy=[...hist.values()].reduce((a,b)=>a+b*b,0),actualGroupEnergy=[...groups.values()].reduce((a,g)=>a+g.count*g.count,0);
results.push({primes,q,n,pairs:n*n,K:hist.size,P:String(P),X:String(X),gcd:String(primitive),vectorCount:vec.size,supportNormGroups:groups.size,groupsWithMultipleSigns:crossSign,oneSquareGroups:singleton,forcedOneSquareGroups:forced,antipodalCollapses:collapsed,maxSquaresInGroup:largest,energy,actualGroupEnergy,groupPopulationCapSum:capSum,independentRecount:true});
}
}
return results;
}
console.log(JSON.stringify(experiment(),null,2));
