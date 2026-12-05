"use strict";

const SCALE = 2 ** 42;
const excluded = new Set([23, 137, 547]);
const primeMemo = new Map();
function prime64(n) {
  if (n < 2n) return false;
  for (const p of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]) {
    if(n%p===0n)return n===p;
  }
  let d=n-1n, twos=0;
  while((d&1n)===0n){d>>=1n;++twos;}
  for(const a of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n]){
    if(a%n===0n)continue;
    let t=d,b=a%n,x=1n;
    while(t){if(t&1n)x=(x*b)%n;b=b*b%n;t>>=1n;}
    if(x===1n||x===n-1n)continue;
    let found=false;
    for(let k=1;k<twos;++k){x=x*x%n;if(x===n-1n){found=true;break;}}
    if(!found)return false;
  }
  return true;
}
function isPrime(n) {
  if (!Number.isSafeInteger(n)) throw Error("Unsafe candidate");
  if (primeMemo.has(n)) return primeMemo.get(n);
  let answer;
  if(n>=16_000_000){answer=prime64(BigInt(n));}
  else {
    answer = n >= 2 && (n === 2 || n % 2 !== 0);
    for (let d = 3; answer && d*d <= n; d+=2) if(n%d===0)answer=false;
  }
  primeMemo.set(n,answer);
  return answer;
}
function subsetsUnder(xs, limit) {
  const parts = [{v: 1, indices: []}];
  for (let i = 0; i < xs.length; ++i) {
    const size = parts.length;
    for (let j = 0; j < size; ++j) {
      if (parts[j].v <= Math.floor(limit / xs[i])) {
        parts.push({v: parts[j].v * xs[i], indices: [...parts[j].indices, i]});
      }
    }
  }
  return parts;
}
function enumerate(st, top, maxJ) {
  const out = [];
  for (const sub of subsetsUnder(st.X, Math.floor((top + 1) / 2))) {
    let power3 = 1;
    for (let j = 0; j <= maxJ && 2 * power3 * sub.v <= top + 1; ++j, power3 *= 3) {
      for (let k = 1, v = 2 * power3 * sub.v; v <= top + 1; ++k, v *= 2) {
        const q = v - 1;
        if (isPrime(q)) out.push({q, j, k, indices: sub.indices});
      }
    }
  }
  return out.sort((a,b) => a.q-b.q);
}
function legalExponent(z) {
  // Consecutive Mersenne-prime exponents through 61. check() independently verifies every smaller exponent.
  return [2,3,5,7,13,17,19,31,61].find(k=>(1n<<BigInt(k))-1n>=BigInt(z));
}
function getK(st) {
  return st.X.reduce((a, p) => a * BigInt(p), 3n ** BigInt(st.c + 1));
}
function strictBudget(st, K, z, H, e, total, scale=SCALE) {
  const base = BigInt(Math.max(2097153, Math.min(H, 6*z-1)));
  const tail = 3n * ((1n << BigInt(e)) - 2n);
  const eps = 1n << 100n;
  const denom = base * tail * BigInt(scale) * eps;
  const lhs = denom / base + 8n * (denom / tail)
    + BigInt(total) * (denom / BigInt(scale)) + denom / eps;
  return lhs * (2n*K) < (2n*K-BigInt(st.D)) * denom;
}
function required(q) {
  return Math.floor((2*SCALE+q-2)/(q-1));
}
function covered(row, price) {
  return row.indices.reduce((sum,i)=>sum+price[i+1],row.j*price[0]);
}
function optimalCover(st, eligible, base) {
  const compressed = new Map();
  for (const row of eligible) {
    const co=[row.j,...st.X.map((_,i)=>Number(row.indices.includes(i)))];
    const residual=required(row.q)-base*(row.j+row.indices.length);
    if(residual<=0)continue;
    const key=co.join(",");
    if(!compressed.has(key)||compressed.get(key).residual<residual)compressed.set(key,{co,residual});
  }
  const constraints=[...compressed.values()], n=st.X.length+1, m=constraints.length;
  const tab=Array.from({length:n+1},()=>new Float64Array(m+n+1));
  for(let i=0;i<n;++i){
    for(let j=0;j<m;++j)tab[i][j]=constraints[j].co[i];
    tab[i][m+i]=1;tab[i][m+n]=i===0?st.c:1;
  }
  for(let j=0;j<m;++j)tab[n][j]=-constraints[j].residual;
  for(let iter=0;iter<4000;++iter){
    let col=-1;
    for(let j=0;j<m+n;++j)if(tab[n][j]<-0.001&&(col<0||tab[n][j]<tab[n][col]))col=j;
    if(col<0){
      const p=Array.from({length:n},(_,i)=>base+Math.max(0,Math.ceil(tab[n][m+i]-1e-7)));
      for(const t of eligible){
        const deficit=required(t.q)-covered(t,p);
        if(deficit>0){if(t.indices.length)p[t.indices[0]+1]+=deficit;else p[0]+=Math.ceil(deficit/t.j);}
      }
      return p;
    }
    let row=-1;
    for(let i=0;i<n;++i){
      if(tab[i][col]<=1e-9)continue;
      if(row<0||tab[i][m+n]/tab[i][col]<tab[row][m+n]/tab[row][col]-1e-9)row=i;
    }
    if(row<0)return null;
    const piv=tab[row][col];
    for(let j=0;j<=m+n;++j)tab[row][j]/=piv;
    for(let i=0;i<=n;++i){if(i===row)continue;const a=tab[i][col];if(Math.abs(a)<1e-12)continue;
      for(let j=0;j<=m+n;++j)tab[i][j]-=a*tab[row][j];
    }
  }
  return null;
}
function priceWitness(st, K, z, H, e, rows) {
  const eligible = rows.filter(t=>z<=t.q && t.q<=H && (t.j>0 || t.indices.length>0));
  const base = required(H);
  const weights = [Math.max(1,st.c),...st.X.map(()=>1)];
  const n = weights.length;
  // Count which variables can satisfy the cheapest constraints. Charges are integer multiples of 2^-24.
  const popularity = Array(n).fill(0);
  for (const t of eligible) {
    const w = 1/(t.q-1);
    if (t.j>0) popularity[0] += w*t.j;
    for (const i of t.indices) popularity[i+1] += w;
  }
  for (let phase=0;phase<2*n+2;++phase) {
    const price=Array(n).fill(base);
    for (const t of eligible) {
      const lack=required(t.q)-covered(t,price);
      if (lack<=0) continue;
      const vars=t.indices.map(i=>[i+1,1]);
      if(t.j>0)vars.push([0,t.j]);
      vars.sort(([u,cu],[v,cv])=>{
        if(phase===0)return popularity[v]*cv/weights[v]-popularity[u]*cu/weights[u];
        if(phase===1)return weights[u]/cu-weights[v]/cv || popularity[v]-popularity[u];
        return ((u+phase)%n)-((v+phase)%n);
      });
      const [i,m]=vars[0];
      price[i]+=Math.ceil(lack/m);
    }
    // Tighten each coordinate while keeping every exact integer inequality.
    for(let s=0;s<n;++s){
      const i=(s+phase)%n; let cut=price[i]-base;
      for(const t of eligible){
        const mult=i===0?t.j:Number(t.indices.includes(i-1));
        if(mult)cut=Math.min(cut,Math.floor((covered(t,price)-required(t.q))/mult));
      }
      price[i]-=cut;
    }
    const total=st.c*price[0]+price.slice(1).reduce((a,b)=>a+b,0);
    if(strictBudget(st,K,z,H,e,total))return price;
  }
  const optimal=optimalCover(st,eligible,base);
  if(optimal && strictBudget(st,K,z,H,e,st.c*optimal[0]+optimal.slice(1).reduce((a,b)=>a+b,0)))return optimal;
  return null;
}
function successors(st,rows,z) {
  return rows.filter(t=>t.q>st.b && t.q<z && !excluded.has(t.q)).map(t=>({
    level:st.level-1, b:t.q, c:st.c-t.j, D:(BigInt(st.D)*(1n<<BigInt(t.k))).toString(),
    X:[...st.X.filter((x,i)=>!t.indices.includes(i)),t.q].sort((a,b)=>a-b)
  }));
}
function witness(st, maxZ=8192, highH = 0) {
  const K=getK(st);
  if(st.level<=0)return null;
  if(2n*K<=BigInt(st.D))return {terminal:true,children:[]};
  const maxH=Math.max(16*maxZ,highH);
  const rows=enumerate(st,maxH,st.c);
  const residue=enumerate(st,Math.max(maxH,maxZ),st.c+1).filter(t=>t.k===1&&t.j>0&&t.q%2097152===1);
  const zChoices=new Set([Math.max(2,st.b+1)]);
  for(const t of rows)if(t.q>=st.b&&t.q<maxZ){zChoices.add(t.q+1);if(t.q>st.b)zChoices.add(t.q);}
  zChoices.add(maxZ);
  for(const z of [...zChoices].filter(z=>z<=maxZ).sort((a,b)=>a-b)) {
    const e=legalExponent(z);
    for(const H of [...new Set([Math.max(2,z-1),2*z,4*z,8*z,16*z,...(highH?[highH]:[])])]){
      if(residue.some(t=>Math.min(st.b+1,z)<=t.q&&t.q<=Math.max(z-1,H)))continue;
      const price=priceWitness(st,K,z,H,e,rows);
      if(price)return {z,H,e,scale:SCALE,rate:price[0],costs:price.slice(1),children:successors(st,rows,z)};
    }
  }
  return null;
}
const ROOT = {level:46,b:43,c:2,D:"16777216",X:[13,19,31,43]};
function check(st, w) {
  if(!w || st.level<1)return false;
  const K=getK(st);
  if(w.terminal)return 2n*K<=BigInt(st.D) && w.children.length===0;
  if(![w.z,w.H,w.e,w.rate,...w.costs].every(Number.isSafeInteger) ||
    w.z<2 || w.H<2 || w.e<2 || w.e>61 || !Number.isSafeInteger(w.scale) || w.scale<=0 ||
    w.costs.length!==st.X.length || BigInt(st.D)>2n*K ||
    [w.rate,...w.costs].some(p=>BigInt(p)*BigInt(w.H-1)<2n*BigInt(w.scale)))return false;
  for(let k=0;k<w.e;k++){const q=(1n<<BigInt(k))-1n;if(q>=BigInt(w.z)&&prime64(q)&&!excluded.has(Number(q)))return false}
  const rows=enumerate(st,Math.max(w.H,w.z-1),st.c+1);
  for(const t of rows) {
    if(t.k===1 && t.j>=1 && Math.min(st.b+1,w.z)<=t.q && t.q<=Math.max(w.z-1,w.H) && t.q%2097152===1)return false;
    if(t.j<=st.c && t.q>=w.z && t.q<=w.H && (t.j>0||t.indices.length) &&
       BigInt(covered(t,[w.rate,...w.costs]))*BigInt(t.q-1)<2n*BigInt(w.scale))return false;
  }
  const total=st.c*w.rate+w.costs.reduce((x,y)=>x+y,0);
  if(!strictBudget(st,K,w.z,w.H,w.e,total,w.scale))return false;
  return JSON.stringify(w.children)===JSON.stringify(successors(st,rows.filter(t=>t.j<=st.c),w.z));
}
function search(st,maxZ=2**45) {
  if(st.level<=0)return null;
  const K=getK(st),diff=2n*K-BigInt(st.D);
  if(diff<=0n)return {terminal:true,children:[]};
  const bits=(2n*K).toString(2).length;
  const shift=BigInt(Math.max(0,bits-900));
  const gap=Number(diff>>shift)/Number((2n*K)>>shift);
  const n=st.X.length+st.c+1;
  const hardCap=2**47;
  if(st.b>=maxZ || !Number.isFinite(gap) || gap<=0)return null;
  const smallH=Math.max(512,Math.min(hardCap,2**Math.ceil(Math.log2(Math.max(2*(st.b+1),32*n/gap)))));
  for(const factor of [1,8,64,512]){
    const proposedH=Math.min(hardCap,smallH*factor);
    const zLimit=Math.min(proposedH,maxZ);
    // A prime in the forbidden residue class applies independently of the cutoff once z>b.
    let H=proposedH;
    for(const sub of subsetsUnder(st.X,Math.floor((proposedH+1)/6))){
      for(let j=1,v=6*sub.v;j<=st.c+1&&v<=proposedH+1;++j,v*=3){
        const q=v-1;
        if(q>st.b&&q%2097152===1&&isPrime(q))H=Math.min(H,q-1);
      }
    }
    if(H<st.b+1)continue;
    const top=Math.min(zLimit,H);
    if(top<st.b+1)continue;
    const rows=enumerate(st,H,st.c);
    const events=[...new Set([st.b+1,...rows.filter(t=>t.q>st.b && t.q<=top && !excluded.has(t.q)).map(t=>t.q),top])].sort((a,b)=>a-b);
    function attempt(z,cut){
      const e=legalExponent(z);
      if(!e || cut<2)return null;
      const prices=priceWitness(st,K,z,cut,e,rows);
      if(!prices)return null;
      return {z,H:cut,e,scale:SCALE,rate:prices[0],costs:prices.slice(1),children:successors(st,rows,z)};
    }
    let best=attempt(top,H);
    if(!best)continue;
    let lo=-1,hi=events.length-1;
    while(hi-lo>1){
      const mid=Math.floor((lo+hi)/2);
      const w=attempt(events[mid],H);
      if(w){hi=mid;best=w;}else lo=mid;
    }
    // Keep the minimal child set and reduce H when the same charges can be found cheaply.
    for(const candidate of [Math.max(2,best.z-1),2*best.z,4*best.z,8*best.z,16*best.z]){
      if(candidate>=H)break;
      const w=attempt(best.z,candidate);
      if(w){best=w;break;}
    }
    if(!check(st,best))throw Error("Invalid generated witness: "+JSON.stringify(st));
    return best;
  }
  return null;
}
if (typeof module !== "undefined") {
  module.exports={ROOT,search,check};
  if(require.main===module){
    const state=process.argv[2]?JSON.parse(process.argv[2]):ROOT;
    const w=search(state);
    process.stdout.write(JSON.stringify({state,witness:w})+"\n");
    if(!w)process.exitCode=1;
  }
}
