function experiment(){
const add=([a,b],[c,d])=>[a+c,b+d],mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],N=([a,b])=>a*a+b*b,mod=(a,p)=>(a%p+p)%p,key=z=>z.join(","),gcd=(a,b)=>b?gcd(b,a%b):a;
function gp(p){for(let a=1;a*a<p;a++){let b=Math.floor(Math.sqrt(p-a*a));if(a*a+b*b===p)return[BigInt(a),BigInt(b)]}throw Error("prime "+p)}
const product=xs=>xs.reduce(mul,[1n,0n]);let rng=0x6d2b79f5;function random(n){rng^=rng<<13;rng^=rng>>>17;rng^=rng<<5;return (rng>>>0)%n}
function run(blocks,targets,n,trials,code=false){
let ps=blocks.flat(),gs=ps.map(gp),G=product(gs),q=N(G),hs=gs.map((_,i)=>product(gs.filter((_,j)=>j!==i))),slots=blocks.flatMap((b,j)=>b.map((p,k)=>({p,j,k}))), b=blocks.length;
let tg=targets.map(p=>({p:BigInt(p),g:gp(p)}));
function classOf(k){return k%4}
function sign(k,t){return ((classOf(k)>>t)&1)?-1n:1n}
let pools=slots.map(({p,j,k},i)=>{
let out=[];for(let x=-40;x<=40;x++)for(let y=-40;y<=40;y++){
let c=[BigInt(x),BigInt(y)],[a,z]=gs[i];
if(mod(c[0]*z-c[1]*a,BigInt(p))===0n)continue;
if(tg.every(({p,g:[u,v]},t)=>{let r=j===b-1?sign(k,t):0n;return mod(c[0]*v+c[1]*u-r*(a*v+z*u),p)===0n}))out.push(c)
}
out.sort((x,y)=>N(x)<N(y)?-1:N(x)>N(y)?1:0);if(!out.length)throw Error("empty pool");return out.slice(0,10)
});
function build(cs){let H=hs.map((a,i)=>mul(a,cs[i])),off=0,groups=blocks.map(z=>{let w=H.slice(off,off+z.length);off+=z.length;return w});let A=[{z:[0n,0n],t:[]}];for(let g of groups)A=A.flatMap(a=>g.map((h,j)=>({z:add(a.z,h),t:[...a.t,j]})));return A.map((a,i)=>({...a,i,X:N(a.z),cl:classOf(a.t[b-1])}))}
function label(a,b){return N(add(a.z,b.z)).toString()}
function measure(A,detail=false){
let labels=new Map(),X=0n,g=0n;
for(let i=0;i<A.length;i++){if(A[i].X>X)X=A[i].X;for(let j=i;j<A.length;j++){let l=label(A[i],A[j]);labels.set(l,(labels.get(l)||0)+1);g=gcd(g,BigInt(l))}}
if(!detail)return{K:labels.size,X,g,labels};
let distinct=new Set(A.map(a=>key(a.z)));if(distinct.size!==A.length||A.some(a=>distinct.has(key(a.z.map(x=>-x)))))throw Error("not disjoint");
let profiles=new Set(),actual=new Set(),E=0,delta=b,opposite=Array(tg.length).fill(0),omitted=Array(tg.length).fill(0),erased=Array(tg.length).fill(0),primeChecks=0,pc=0,cleanPins=0;
let off=0,idx=blocks.map(bl=>{let m=off;off+=bl.length;return m});
for(const a of A){
for(let t=0;t<tg.length;t++){let {p,g:[u,v]}=tg[t],res=mod(a.z[0]*v+a.z[1]*u,p),expected=mod(sign(a.t[b-1],t)*(G[0]*v+G[1]*u),p);if(res===0n||res!==expected)throw Error("sign")}
let buckets=new Map();let low=0;
for(const z of A){
let L=N(add(a.z,z.z)),k=L.toString(),d=0,e=0;
profiles.add(a.t.map((v,j)=>[Math.min(v,z.t[j]),Math.max(v,z.t[j])].join(":")).join("|"));actual.add(k);
let hidden=[];
for(let j=0;j<b;j++){let t=z.t[j];if(t!==a.t[j]){d++;let pr=BigInt(blocks[j][t]);if(L%pr===0n){e++;hidden.push(j)}}for(let h=0;h<blocks[j].length;h++){let i=idx[j]+h,p=BigInt(ps[i]),[u,v]=gs[i],vsum=add(a.z,z.z);if((mod(vsum[0]*v-vsum[1]*u,p)===0n)!==(a.t[j]!==h&&z.t[j]!==h))throw Error("chosen coverage");primeChecks++}}
if(d&&d<delta)delta=d;E+=e;if(!e)low++;
for(let t=0;t<tg.length;t++){let {p}=tg[t];let pi=ps.indexOf(Number(p)),sl=slots[pi];let op=sign(a.t[b-1],t)!==sign(z.t[b-1],t);if(op)opposite[t]++;if(a.t[sl.j]===sl.k||z.t[sl.j]===sl.k){omitted[t]++;if(L%p===0n)erased[t]++;if((L%p===0n)!==op)throw Error("erase")}}
if(!buckets.has(k))buckets.set(k,[]);let bs=buckets.get(k);
for(let h of bs){for(let j=0;j<b;j++)if(z.t[j]!==h.t[j]&&!hidden.includes(j)&&!h.hidden.includes(j))throw Error("hidden union");pc++}bs.push({t:z.t,hidden});
}
cleanPins=Math.max(cleanPins,low);
}
if(actual.size!==labels.size)throw Error("palette");const threshold=Math.floor((delta-1)/2)+1;let bound=Math.max(0,n-Math.floor(E/(n*threshold)));if(actual.size<bound)throw Error("code lower");
return {n:A.length,K:actual.size,X,g,q,profiles:profiles.size,E,delta,threshold,bound,cleanPins,opposite,omitted,erased,primeChecks,collisionPairs:pc,points:A.map(({z,t,cl})=>({z,t,cl}))}
}
// choose primitive coefficients with low maximal radius on the full pool
let best=null;for(let t=0;t<30;t++){let cs=pools.map(z=>z[t===0?0:random(z.length)]),A=build(cs),v=measure(A);if(v.g===1n&&(!best||v.X<best.X))best={cs,A,X:v.X}}
if(!best)throw Error("primitive full pool");let {cs,A}=best;
let quotas=[0,0,0,0],initial=[],frozen;
if(code){initial=A.filter(a=>a.t[2]===(a.t[0]+a.t[1])%5&&a.t[3]===(a.t[0]+2*a.t[1])%5);if(initial.length!==n)throw Error("code");for(let a of initial)quotas[a.cl]++;frozen=initial.reduce((a,z)=>a.X>=z.X?a:z)}
else{quotas.fill(n/4);let gs=[0,1,2,3].map(cl=>A.filter(a=>a.cl===cl).sort((a,z)=>a.X<z.X?-1:a.X>z.X?1:0));for(let cl=0;cl<4;cl++){let group=gs[cl],lim=Math.min(group.length,Math.max(quotas[cl],Math.floor(group.length*0.85)));let pool=group.slice(0,lim);for(let j=0;j<quotas[cl];j++){let k=random(pool.length);initial.push(pool.splice(k,1)[0])}}frozen=initial.reduce((a,z)=>a.X>=z.X?a:z)}
let candidates=A.filter(a=>a.X<=frozen.X),out=initial.slice(),v=measure(out);if(v.g!==1n)throw Error("initial nonprimitive");
let labels=v.labels,used=new Set(out.map(a=>a.i)),accepts=0;
function change(l,delta){let x=(labels.get(l)||0)+delta;if(x<0)throw Error("negative");if(x)labels.set(l,x);else labels.delete(l)}
for(let t=0;t<trials;t++){let i=random(out.length),old=out[i];if(old.i===frozen.i)continue;let neu=candidates[random(candidates.length)];if(neu.cl!==old.cl||used.has(neu.i))continue;let before=labels.size;
for(let j=0;j<out.length;j++)change(label(old,out[j]),-1);out[i]=neu;for(let j=0;j<out.length;j++)change(label(neu,out[j]),1);
if(labels.size<before){let w=measure(out);if(w.g===1n&&w.K===labels.size){used.delete(old.i);used.add(neu.i);accepts++;continue}}
for(let j=0;j<out.length;j++)change(label(neu,out[j]),-1);out[i]=old;for(let j=0;j<out.length;j++)change(label(old,out[j]),1);
}
let c=measure(initial,true),a=measure(out,true);if(c.X!==a.X||c.g!==1n||a.g!==1n||c.K<a.K)throw Error("control");return{blocks,targets,coefficients:cs,quotas,code,trials,accepts,fullSize:A.length,candidates:candidates.length,control:c,optimized:a}
}
return [
run([[5,13,17],[29,37,41],[73,89,97,101]],[5,29],16,2000),
run([[5,13,17,29],[37,41,53,61],[101,109,113,137,149,157,173,181]],[5,37],64,4000),
run([[5,13,17,29],[37,41,53,61],[73,89,97,101],[137,149,157,173,181,193,197,229]],[5,37],128,6000),
run([[5,13,17,29,37],[41,53,61,73,89],[97,101,109,113,137],[149,157,173,181,193]],[5,41],25,2000,true)
]
}
console.log(JSON.stringify(experiment(),(_,x)=>typeof x==='bigint'?x.toString():x,2));
