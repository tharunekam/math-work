const combos = function*(a,k,i=0,p=[]){if(!k){yield p;return}for(let j=i;j<=a.length-k;j++)yield* combos(a,k-1,j+1,[...p,a[j]])};
function test(n,k,adj,es){
let trials=0,strict=0,strictLong=0,best=null;
for(const E of es){const h=E.length;const W=Array.from({length:h},(_,i)=>n+i);const old=x=>x<n?x:E[x-n];let full=[new Map(),new Map()];
for(const K of combos(Array.from({length:n+h},(_,i)=>i),k)){let X=[],colors=new Set();for(const [a,b] of combos(K,2)){if(E.includes(a)&&b>=n)X.push(E.indexOf(a)*h+b-n);else colors.add(adj(old(a),old(b)));}if(X.length&&colors.size<=1){X.sort((a,b)=>a-b);for(const c of colors.size?[...colors]:[0,1])full[c].set(X.join(","),X)}}
for(let l=0;l<=h;l++){const L=new Set(Array.from({length:l},(_,i)=>i*h+i));let P=new Set(Array.from({length:h*h},(_,i)=>i).filter(p=>!L.has(p)));let fam=full.map(f=>[...f.values()].filter(K=>K.every(p=>P.has(p))));while(true){const sides=fam.map(f=>new Set(f.filter(K=>K.every(p=>P.has(p))).flat()));let N=new Set([...P].filter(p=>sides[0].has(p)&&sides[1].has(p)));if(N.size===P.size)break;P=N}
fam=fam.map(f=>f.filter(K=>K.every(p=>P.has(p))));const match=Q=>{let m=Array(h).fill(-1),out=0;function dfs(e,s){for(let w=0;w<h;w++)if(Q.has(e*h+w)&&!s.has(w)){s.add(w);if(m[w]<0||dfs(m[w],s)){m[w]=e;return true}}return false}for(let e=0;e<h;e++)if(dfs(e,new Set()))out++;return out};
let M=new Set();let long=fam.flat().filter(K=>K.length>2);while(long.length){let freq=new Map();for(const K of long)for(const p of K)freq.set(p,(freq.get(p)||0)+1);let p=[...freq].sort((a,b)=>b[1]-a[1]||a[0]-b[0])[0][0];M.add(p);long=long.filter(K=>!K.includes(p))}
let short=fam.map(f=>f.filter(K=>K.length<=2&&K.every(p=>!M.has(p))));let good=new Set([...P].filter(p=>!M.has(p)));let neighbors=new Map([...good].map(p=>[p,new Set()]));for(const K of short.flat())if(K.length===2){neighbors.get(K[0]).add(K[1]);neighbors.get(K[1]).add(K[0])}
let paint=new Map();while(good.size){let S=[good.values().next().value];good.delete(S[0]);for(let i=0;i<S.length;i++)for(const p of neighbors.get(S[i]))if(good.delete(p))S.push(p);const C=short.map(f=>f.filter(K=>S.includes(K[0])));let sat=false;for(let mask=0;mask<2**S.length;mask++){if(C.every((f,c)=>f.every(K=>K.some(p=>((mask>>S.indexOf(p))&1)!==c)))){sat=true;for(const p of S)paint.set(p,(mask>>S.indexOf(p))&1);break}}if(!sat)for(const p of S)M.add(p)}
for(const p of M)paint.set(p,0);for(let c=0;c<2;c++)for(const K of fam[c])if(K.every(p=>paint.get(p)===c)&&!K.some(p=>M.has(p)))throw Error("invalid exception certificate");
const a=match(P),b=match(M);if(h-l>b)throw Error("Hall violation");trials++;if(b<a){strict++;if(fam.flat().some(K=>K.length>2))strictLong++;if(!best||a-b>best.drop)best={E,l,P:[...P],M:[...M],a,b,drop:a-b,fam}}}}
return {trials,strict,strictLong,best}}
function main(){
const C5=test(5,3,(a,b)=>+([1,4].includes((a-b+5)%5)),[...Array(4)].flatMap((_,i)=>[...combos([0,1,2,3,4],i+1)]));const q=new Set(Array.from({length:16},(_,i)=>(i+1)**2%17));const P=test(17,4,(a,b)=>+q.has((a-b+17)%17),[...Array(4)].flatMap((_,i)=>[...combos(Array.from({length:17},(_,j)=>j),i+1)].slice(0,40)));return {C5,P}}
console.log(JSON.stringify(main(),null,2));
