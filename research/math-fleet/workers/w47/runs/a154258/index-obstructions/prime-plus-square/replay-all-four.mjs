import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import assert from "node:assert/strict";
const enumerate = (parity,budget,reserved=[],threshold=600,cap=2e6)=>{
const g=(a,b)=>{while(b){let r=a%b;a=b;b=r}return a}, modpow=(a,e,n)=>{let r=1n;for(;e;e>>=1n,a=a*a%n)if(e&1n)r=r*a%n;return r};
const small=[];for(let i=2;i<=1500;i++)if(small.every(p=>p*p>i||i%p!==0))small.push(i);
const probable=n=>{let d=n-1n,k=0;while(d%2n===0n){d/=2n;k++}for(let w of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n,3n,5n,7n,11n,13n]){if(w%n===0n)continue;let x=modpow(w,d,n);if(x===1n||x===n-1n)continue;let ok=false;for(let j=1;j<k;j++){x=x*x%n;if(x===n-1n){ok=true;break}}if(!ok)return false}return true};const large=new Set, factorsCache=new Map;let largest=0n;const factor=n=>{if(n<0n)n=-n;if(n===0n)throw Error("zero difference");if(n>largest)largest=n;const key=String(n);if(factorsCache.has(key))return factorsCache.get(key);let out=[];const split=m=>{if(m===1n)return;if(probable(m)){if(m>=2n**64n)large.add(String(m));out.push(m);return}for(let step=1n;step<120n;step++){let x=2n,y=2n,z=1n;const f=a=>(a*a+step)%m;for(let i=0;i<180000&&z===1n;i++){x=f(x);y=f(f(y));z=g(x>y?x-y:y-x,m)}if(z>1n&&z<m){split(z);split(m/z);return}}throw Error("factor budget "+m)};for(const p0 of small){let p=BigInt(p0);if(p*p>n)break;if(n%p===0n){out.push(p);while(n%p===0n)n/=p}}split(n);out=[...new Set(out)];factorsCache.set(key,out);return out};
let F=[0n,1n];for(let i=2;i<=threshold;i++)F.push(F.at(-1)+F.at(-2));const ids=F.map((_,t)=>t).filter(t=>t>=2&&(parity===0?t%3!==0:t%3===0)),sq=F.map(x=>x*x),periods=new Map;function period(p){const k=String(p);if(periods.has(k))return periods.get(k);let a=0n,b=1n,j=0;do{[a,b]=[b,(a+b)%p];if(++j>3000000)throw Error("period "+p)}while(a!==0n||b!==1n);periods.set(k,j);return j}
const smalln=q=>Number(q)<=Number.MAX_SAFE_INTEGER?Number(q):String(q);const found=[],visited=new Set,unresolved=[],stats=Array(budget+1).fill(0);function go(S,k){const key=S.map(x=>x.join(":")).sort().join(",");if(visited.has(key))return;visited.add(key);if(visited.size>cap)throw Error("node budget");stats[k]++;let missed=ids.filter(t=>S.every(([p,r])=>sq[t]%p!==r));if(!missed.length){let T=3;for(const[p]of S){const ps=period(p);T=T/Number(g(BigInt(T),BigInt(ps)))*ps}if(T>threshold-2){let a=0n,b=1n,M=S.reduce((a,c)=>a*c[0],2n);if(T>5000000){unresolved.push([key,"long period",T]);return}let ok=true;for(let t=0;t<T;t++){if((parity===0?t%3!==0:t%3===0)&&S.every(([p,r])=>a*a%p!==r)){ok=false;break}[a,b]=[b,(a+b)%M]}if(!ok){unresolved.push([key,"late escape",T]);return}}found.push(S.map(([p,r])=>[smalln(p),smalln(r)]).sort((a,b)=>Number(a[0])-Number(b[0])));return}
if(!k)return;const used=new Set(S.map(x=>String(x[0]))),poss=new Map;function put(p,t){if(p===2n||used.has(String(p)))return;const r=sq[t]%p;poss.set(p+":"+r,[p,r])}
if(k===1){if(missed.length<2){unresolved.push([key,"one sample"]);return}const t=missed[0],u=missed[1],v=missed.slice(1,36).reduce((d,i)=>g(d,sq[i]-sq[t]),0n);if(v===1n)return;for(const d of [F[u]-F[t],F[u]+F[t]])for(const p of factor(g(d,v)))if(v%p===0n)put(p,t)}
else{if(missed.length<k+1){unresolved.push([key,"short sample"]);return}const T=missed.slice(0,k+1);for(let i=0;i<T.length;i++)for(let j=0;j<i;j++)for(const d of [F[T[i]]-F[T[j]],F[T[i]]+F[T[j]]])for(const p of factor(d))put(p,T[i]);}
for(const col of poss.values())go([...S,col],k-1)}go(reserved.map(([p,r])=>[BigInt(p),BigInt(r)]),budget);const mins=found.filter(C=>!found.some(S=>S.length<C.length&&S.every(([p,r])=>C.some(([a,b])=>a===p&&b===r))));return {parity,budget,reserved,visited:visited.size,stats,largest:String(largest),uncertified:[...large],unresolved,found:mins}};
const classify = (S,e)=>{const gcd=(a,b)=>b?gcd(b,a%b):a,eg=(a,b)=>{if(!b)return [1n,0n];let [x,y]=eg(b,a%b);return[y,x-a/b*y]},period=p=>{let x=0n,y=1n,j=0;do{[x,y]=[y,(x+y)%p];j++}while(x||y!==1n);return BigInt(j)};let M=2n,A=BigInt(e),L=3n,PP=[2n];for(const [p0,r0]of S){let p=BigInt(p0),r=BigInt(r0),j=((r-A)*eg(M,p)[0]%p+p)%p;A+=M*j;M*=p;PP.push(p);let T=period(p);L=L/gcd(L,T)*T};let x=0n,y=1n,units=0,exc={};for(let t=0;t<Number(L);t++){let z=(A-x*x%M+M)%M;if(gcd(z,M)===1n)units++;for(const p of PP)if(z===p){(exc[String(p)]??=[]).push(t)}[x,y]=[y,(x+y)%M]}if(x!==0n||y!==1n||units)throw Error("period or unit disagreement "+S);return {parity:e,classes:S,a:String(A),m:String(M),period:Number(L),prime_equalities:exc}};
const read = name => JSON.parse(readFileSync(fileURLToPath(new URL(name, import.meta.url)), "utf8"));
const collected = [];
for (const parity of [0, 1]) {
  const answer = enumerate(parity, 4);
  assert.deepEqual(answer.uncertified, []);
  assert.deepEqual(answer.unresolved, []);
  const rows = answer.found.map(s => classify(s, parity));
  const archive = read(parity ? "four-all-odd.json" : "four-all-even.json");
  assert.equal(answer.visited, archive.tree_states);
  assert.deepEqual(answer.stats, archive.states_by_remaining_budget);
  assert.deepEqual(rows, archive.classes);
  for (const row of rows) for (const [p] of row.classes) {
    for (let d=2; d*d<=p; d++) assert.notEqual(p%d, 0);
  }
  collected.push(rows);
  console.log(parity ? "odd" : "even", answer.visited, "partial systems;", rows.length, "minimal covers");
}
const compatible = new Map();
for (const even of collected[0]) for (const odd of collected[1]) {
  const joint = new Map(even.classes);
  if (odd.classes.some(([p,r]) => joint.has(p) && joint.get(p)!==r)) continue;
  for (const [p,r] of odd.classes) joint.set(p,r);
  if (joint.size>4) continue;
  const sorted = [...joint].sort(([a],[b])=>a-b);
  compatible.set(JSON.stringify(sorted), sorted);
}
const unions=[...compatible.values()];
const minimal=unions.filter(s=>!unions.some(t=>t.length<s.length && t.every(([p,r])=>s.some(([q,v])=>q===p && v===r))));
const projection=minimal.map(classes=>{
  const even=classify(classes,0), odd=classify(classes,1), m=BigInt(even.m)/2n;
  return {classes, a:String(BigInt(even.a)%m),m:String(m),period:even.period,even_eq:even.prime_equalities,odd_eq:odd.prime_equalities};
}).sort((a,b)=>Number(a.m)-Number(b.m)||Number(a.a)-Number(b.a));
assert.deepEqual(projection,read("four-all-odd-modulus.json"));
console.log("All nine odd-modulus obstruction patterns checked, including the exceptional-prime test.");
