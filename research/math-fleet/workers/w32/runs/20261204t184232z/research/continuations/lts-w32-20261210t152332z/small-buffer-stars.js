function smallBufferStars(b){
 const mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],N=([x,y])=>x*x+y*y,conj=([x,y])=>[x,-y],add=([x,y],[u,v])=>[x+u,y+v],sub=([x,y],[u,v])=>[x-u,y-v],gcd=(a,b)=>b?gcd(b,a%b):a,assert=(x,m)=>{if(!x)throw Error(m)},key=a=>a.join(",");
 const delta=[2n,1n],bar=conj(delta),factors=[[3n,2n],[4n,1n],[5n,2n],[6n,1n],[5n,4n],[7n,2n],[6n,5n],[8n,3n]].slice(0,b);
 const V=Array.from({length:2**b},(_,i)=>factors.reduce((z,d,j)=>mul(z,(i>>j&1)?conj(d):d),[1n,0n]));
 const L=N(V[0]);assert(new Set(V.map(key)).size===V.length&&V.every(v=>N(v)===L&&N(v)%5n!==0n),"same sphere");
 // a chosen much larger than the entire circle; residue mod 25 determines integrality and unit condition.
 const shift=25n*(L+1n);let best=null;
 for(let r=1n;r<25n;r++)if(r%5n!==0n){
 const a=[shift+r,0n],T=[];
 for(const v of V){const z=mul(sub(v,mul(delta,a)),delta);if(z.some(x=>x%5n!==0n))continue;const w=z.map(x=>x/5n);if(N(w)%5n!==0n)T.push(w)}
 if(!best||T.length>best.T.length)best={a,T,r};
 }
 const {a,T,r}=best,A=[[1n,0n],[1n,1n],a,...T],baseKeys=new Set(A.map(key));assert(baseKeys.size===A.length&&A.every(w=>N(w)%5n!==0n&&!baseKeys.has(key(w.map(x=>-x)))),"base");
 const C=[...A.map(w=>mul(delta,w)),...A.map(w=>mul(bar,w))],keys=new Set(C.map(key));assert(keys.size===C.length&&C.every(w=>!keys.has(key(w.map(x=>-x)))),"lift");
 let G=0n,pairs=0,commonEdges=0,maxFiber=0;
 const all=new Set(),within=new Set(),cross=new Set(),n0=A.length;
 for(let i=0;i<C.length;i++){const row=new Map();for(let j=0;j<C.length;j++){const d=N(add(C[i],C[j]));assert(d>0n,"positive");const same=(i<n0)===(j<n0);assert((d%5n===0n)===same,"exact buffer partition");(same?within:cross).add(d);all.add(d);G=gcd(G,d);pairs++;if(d===L)commonEdges++;row.set(d,(row.get(d)||0)+1)}maxFiber=Math.max(maxFiber,...row.values())}
 for(const t of T)assert(N(add(mul(delta,a),mul(bar,t)))===L,"pinned witness");
 assert(G===1n&&all.size===within.size+cross.size&&T.length*5>=V.length,"primitive and pigeonhole");
 return {b,factors:factors.map(w=>w.map(String)),r:String(r),A:A.map(w=>w.map(String)),L:String(L),n0,n:C.length,K:all.size,Kwithin:within.size,Kcross:cross.size,selected:T.length,total:V.length,maxFiber,commonEdges,pairs,G:String(G)};
}
console.log(JSON.stringify([3,4,5,6,7,8].map(smallBufferStars),null,2));
