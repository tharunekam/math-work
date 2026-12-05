// Exact five-prime search with the proven period-universe restriction.
const enumerate=(parity,budget,reserved=[],threshold=600,cap=2e6)=>{
const g=(a,b)=>{while(b){let r=a%b;a=b;b=r}return a}, modpow=(a,e,n)=>{let r=1n;for(;e;e>>=1n,a=a*a%n)if(e&1n)r=r*a%n;return r};
const small=[];for(let i=2;i<=1500;i++)if(small.every(p=>p*p>i||i%p!==0))small.push(i);
const fibTable=[0n,1n];while(fibTable.length<2000)fibTable.push(fibTable.at(-1)+fibTable.at(-2));const w=n=>{let s=0;for(let p=2;p<=n;p++){while(n%p===0){s+=p-1;n/=p}}return s};const maxD=2*3**(budget+reserved.length-1);let capProduct=1n;for(let d=1;d<=maxD;d++)if(w(d)<=2*(budget+reserved.length)-1){let n=12*d;if(n+1>=fibTable.length)throw Error("Fibonacci period limit");capProduct*=g(fibTable[n],fibTable[n+1]-1n)};const probable=n=>{let d=n-1n,k=0;while(d%2n===0n){d/=2n;k++}for(let w of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n,3n,5n,7n,11n,13n]){if(w%n===0n)continue;let x=modpow(w,d,n);if(x===1n||x===n-1n)continue;let ok=false;for(let j=1;j<k;j++){x=x*x%n;if(x===n-1n){ok=true;break}}if(!ok)return false}return true};const large=new Set, factorsCache=new Map;let largest=0n;const factor=n=>{if(n<0n)n=-n;if(n===0n)throw Error("zero difference");n=g(n,capProduct);if(n>largest)largest=n;const key=String(n);if(factorsCache.has(key))return factorsCache.get(key);let out=[];const split=m=>{if(m===1n)return;if(probable(m)){if(m>=2n**64n)large.add(String(m));out.push(m);return}if(m>1000000000000n){for(let h=3;h<fibTable.length;h++){let d=g(fibTable[h]%m,m);if(d>1n&&d<m){split(d);split(m/d);return}}}for(let step=1n;step<15n;step++){let x=2n,y=2n,z=1n;const f=a=>(a*a+step)%m;for(let i=0;i<180000&&z===1n;i++){x=f(x);y=f(f(y));z=g(x>y?x-y:y-x,m)}if(z>1n&&z<m){split(z);split(m/z);return}}throw Error("factor budget "+m)};for(const p0 of small){let p=BigInt(p0);if(p*p>n)break;if(n%p===0n){out.push(p);while(n%p===0n)n/=p}}split(n);out=[...new Set(out)];factorsCache.set(key,out);return out};
let F=[0n,1n];for(let i=2;i<=threshold;i++)F.push(F.at(-1)+F.at(-2));const ids=F.map((_,t)=>t).filter(t=>t>=2&&(parity===0?t%3!==0:t%3===0)),sq=F.map(x=>x*x),periods=new Map;function period(p){const k=String(p);if(periods.has(k))return periods.get(k);let a=0n,b=1n,j=0;do{[a,b]=[b,(a+b)%p];if(++j>3000000)throw Error("period "+p)}while(a!==0n||b!==1n);periods.set(k,j);return j}
const smalln=q=>Number(q)<=Number.MAX_SAFE_INTEGER?Number(q):String(q);const found=[],visited=new Set,unresolved=[],stats=Array(budget+1).fill(0);function go(S,k){const key=S.map(x=>x.join(":")).sort().join(",");if(visited.has(key))return;visited.add(key);if(visited.size>cap)throw Error("node budget");stats[k]++;let missed=ids.filter(t=>S.every(([p,r])=>sq[t]%p!==r));if(!missed.length){let T=3;for(const[p]of S){const ps=period(p);T=T/Number(g(BigInt(T),BigInt(ps)))*ps}if(T>threshold-2){let a=0n,b=1n,M=S.reduce((a,c)=>a*c[0],2n);if(T>5000000){unresolved.push([key,"long period",T]);return}let ok=true;for(let t=0;t<T;t++){if((parity===0?t%3!==0:t%3===0)&&S.every(([p,r])=>a*a%p!==r)){ok=false;break}[a,b]=[b,(a+b)%M]}if(!ok){unresolved.push([key,"late escape",T]);return}}found.push(S.map(([p,r])=>[smalln(p),smalln(r)]).sort((a,b)=>Number(a[0])-Number(b[0])));return}
if(!k)return;const used=new Set(S.map(x=>String(x[0]))),poss=new Map;function put(p,t){if(p===2n||used.has(String(p)))return;const r=sq[t]%p;poss.set(p+":"+r,[p,r])}
if(k===1){if(missed.length<2){unresolved.push([key,"one sample"]);return}const t=missed[0],u=missed[1],v=missed.slice(1,36).reduce((d,i)=>g(d,sq[i]-sq[t]),0n);if(v===1n)return;for(const d of [F[u]-F[t],F[u]+F[t]])for(const p of factor(g(d,v)))if(v%p===0n)put(p,t)}
else{if(missed.length<k+1){unresolved.push([key,"short sample"]);return}const T=missed.slice(0,k+1);for(let i=0;i<T.length;i++)for(let j=0;j<i;j++)for(const d of [F[T[i]]-F[T[j]],F[T[i]]+F[T[j]]])for(const p of factor(d))put(p,T[i]);}
for(const col of poss.values())go([...S,col],k-1)}go(reserved.map(([p,r])=>[BigInt(p),BigInt(r)]),budget);const mins=found.filter(C=>!found.some(S=>S.length<C.length&&S.every(([p,r])=>C.some(([a,b])=>a===p&&b===r))));return {parity,budget,reserved,visited:visited.size,stats,largest:String(largest),uncertified:[...large],unresolved,found:mins}};
const parity=Number(process.argv[2]??1);
const answer=enumerate(parity,5,[],850,500000);
const open=answer.unresolved.filter(([s,kind])=>s.split(",").length<5 || kind!=="late escape");
if(open.length) throw Error("Unfinished branches: "+JSON.stringify(open));
console.log(JSON.stringify({states:answer.visited,negativeLate:answer.unresolved.length,largePrimes:answer.uncertified,counts:answer.found.reduce((a,s)=>(a[s.length]=(a[s.length]||0)+1,a),{})}));

if (process.argv.includes("--compare")) {
  const {readFileSync} = await import("node:fs");
  const {default: assert} = await import("node:assert/strict");
  const read = file => readFileSync(new URL(file, import.meta.url), "utf8");
  const json = name => JSON.parse(read(name));
  const key = s => s.map(([p,r]) => String(p) + ":" + String(r)).join(",");
  const parityName = parity ? "odd" : "even";
  const expected = json("four-all-" + parityName + ".json").classes.map(row => key(row.classes));
  if (parity) {
    for (let i=1; i<=9; i++) {
      const lines=read("five-prime-odd-systems-"+i+".tsv").trim().split("\n");
      expected.push(...lines.map(row=>row.split("\t").join(",")));
    }
  } else {
    for (let i=1; i<=5; i++) {
      const rows=json("five-prime-even-0"+i+".json");
      expected.push(...rows.map(row => key(row.classes)));
    }
  }
  const roots=new Set(json("five-large-mixed-certificates.json").map(node => node.n));
  for (const n of answer.uncertified) assert(roots.has(n), "Uncertified primality "+n);
  assert.deepEqual(answer.found.map(key).sort(), expected.sort());
  console.log("Exact search recovered every one of the "+expected.length+" archived "+parityName+" systems.");
}
