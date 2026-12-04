const combos = function*(a,k,i=0,p=[]){if(!k){yield p;return}for(let j=i;j<=a.length-k;j++)yield* combos(a,k-1,j+1,[...p,a[j]])};
function match(h,Q){let m=Array(h).fill(-1),out=0;function dfs(e,s){for(let w=0;w<h;w++)if(Q.has(e*h+w)&&!s.has(w)){s.add(w);if(m[w]<0||dfs(m[w],s)){m[w]=e;return true}}return false}for(let e=0;e<h;e++)if(dfs(e,new Set()))out++;return out}
function greedy(long){let M=new Set();while(long.length){let f=new Map();for(const K of long)for(const p of K)f.set(p,(f.get(p)||0)+1);let p=[...f].sort((a,b)=>b[1]-a[1]||a[0]-b[0])[0][0];M.add(p);long=long.filter(K=>!K.includes(p))}return M}
function shortsolve(P,fam){let good=new Set(P),N=new Map([...P].map(p=>[p,new Set()])),short=fam.map(f=>f.filter(K=>K.length<=2&&K.every(p=>P.has(p))));for(const K of short.flat())if(K.length===2){N.get(K[0]).add(K[1]);N.get(K[1]).add(K[0])}
let M=new Set(),parts=[],paint=new Map(),reach=new Map();
while(good.size){let S=[good.values().next().value];good.delete(S[0]);for(let i=0;i<S.length;i++)for(const p of N.get(S[i]))if(good.delete(p))S.push(p);const C=short.map(f=>f.filter(K=>S.includes(K[0]))),A=new Map(S.flatMap(p=>[[2*p,new Set([2*p])],[2*p+1,new Set([2*p+1])]]));
for(let c=0;c<2;c++)for(const K of C[c]){const p=K[0],q=K[K.length-1];A.get(2*p+c).add(2*q+1-c);A.get(2*q+c).add(2*p+1-c)}
for(const v of A.keys()){let R=A.get(v),queue=[...R];for(let i=0;i<queue.length;i++)for(const u of A.get(queue[i]))if(!R.has(u)){R.add(u);queue.push(u)}}
const unsat=S.some(p=>A.get(2*p).has(2*p+1)&&A.get(2*p+1).has(2*p));let masks=[];for(let mask=0;mask<2**S.length;mask++){if(C.every((f,c)=>f.every(K=>K.some(p=>((mask>>S.indexOf(p))&1)!==c))))masks.push(mask)}
if(unsat!==!masks.length)throw Error("SCC criterion");if(unsat)for(const p of S)M.add(p);else {parts.push({S,masks});for(const p of S)paint.set(p,(masks[0]>>S.indexOf(p))&1);for(const [v,R] of A)reach.set(v,R)}
}return {M,parts,paint,reach}}
function test(n,k,adj,es){
let trials=0,strict=0,better=0,worse=0,pruned=0,compressed=0,checked=0,best=null;
for(const E of es){const h=E.length,old=x=>x<n?x:E[x-n];let full=[new Map(),new Map()];
for(const K of combos(Array.from({length:n+h},(_,i)=>i),k)){let X=[],colors=new Set();for(const [a,b] of combos(K,2)){if(E.includes(a)&&b>=n)X.push(E.indexOf(a)*h+b-n);else colors.add(adj(old(a),old(b)));}if(X.length&&colors.size<=1){X.sort((a,b)=>a-b);for(const c of colors.size?[...colors]:[0,1])full[c].set(X.join(","),X)}}
for(let l=0;l<=h;l++){let P=new Set(Array.from({length:h*h},(_,i)=>i).filter(p=>!(Math.floor(p/h)===p%h&&p%h<l)));let fam=full.map(f=>[...f.values()].filter(K=>K.every(p=>P.has(p))));while(true){const sides=fam.map(f=>new Set(f.filter(K=>K.every(p=>P.has(p))).flat()));let N=new Set([...P].filter(p=>sides[0].has(p)&&sides[1].has(p)));if(N.size===P.size)break;P=N}
fam=fam.map(f=>f.filter(K=>K.every(p=>P.has(p))));const oldM=greedy(fam.flat().filter(K=>K.length>2));const oldSol=shortsolve(new Set([...P].filter(p=>!oldM.has(p))),fam);const baseline=match(h,new Set([...oldM,...oldSol.M]));
const {M,parts,paint,reach}=shortsolve(P,fam);let surviving=[];
for(let c=0;c<2;c++)for(const K of fam[c])if(K.length>2&&!K.some(p=>M.has(p))){
const impossible=K.some(p=>K.some(q=>reach.get(2*p+c).has(2*q+1-c)));
const bruteImpossible=parts.some(({S,masks})=>{const T=K.filter(p=>S.includes(p));return !masks.some(mask=>T.every(p=>((mask>>S.indexOf(p))&1)===c))});
if(impossible!==bruteImpossible)throw Error("pin criterion");checked++;
if(impossible){pruned++;continue}
const K2=K.filter((q,j)=>!K.some((p,i)=>p!==q&&reach.get(2*p+c).has(2*q+c)&&(!reach.get(2*q+c).has(2*p+c)||i<j)));
if(!K2.length)throw Error("empty reduction");
for(const {S,masks} of parts){const A=K.filter(p=>S.includes(p)),B=K2.filter(p=>S.includes(p));for(const mask of masks)if(A.every(p=>((mask>>S.indexOf(p))&1)===c)!==B.every(p=>((mask>>S.indexOf(p))&1)===c))throw Error("compression")}
if(K2.length<K.length)compressed++;
surviving.push(K2)
}
const M2=greedy(surviving);const all=new Set([...M,...M2]);for(const p of M)paint.set(p,0);
for(let c=0;c<2;c++)for(const K of fam[c])if(K.every(p=>paint.get(p)===c)&&!K.some(p=>all.has(p)))throw Error("invalid exception certificate");
const a=match(h,P),b=match(h,all);if(h-l>b)throw Error("Hall gate");trials++;if(b<a)strict++;if(b<baseline){better++;if(!best||baseline-b>best.drop)best={E,l,baseline,newBound:b,drop:baseline-b,M:[...M],M2:[...M2]}}if(b>baseline)worse++;
}}
return {trials,strict,better,worse,checked,pruned,compressed,best}}
function main(){const C5=test(5,3,(a,b)=>+([1,4].includes((a-b+5)%5)),[...Array(4)].flatMap((_,i)=>[...combos([0,1,2,3,4],i+1)]));const q=new Set(Array.from({length:16},(_,i)=>(i+1)**2%17));const P=test(17,4,(a,b)=>+q.has((a-b+17)%17),[...Array(4)].flatMap((_,i)=>[...combos(Array.from({length:17},(_,j)=>j),i+1)].slice(0,40)));return {C5,P}}
console.log(JSON.stringify(main(),null,2));
