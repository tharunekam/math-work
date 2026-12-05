"use strict";

const SCALE = 1 << 24;
const excluded = new Set([23, 137, 547]);
const primeMemo = new Map();
function isPrime(n) {
  if (primeMemo.has(n)) return primeMemo.get(n);
  let answer = n >= 2 && (n === 2 || n % 2 !== 0);
  for (let d = 3; answer && d * d <= n; d += 2) {
    if (n % d === 0) answer = false;
  }
  primeMemo.set(n, answer);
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
  for (let k = 2; k <= 30; ++k) {
    const q = 2 ** k - 1;
    if (q >= z && !excluded.has(q) && isPrime(q)) return k;
  }
  throw Error("No bounded Mersenne exponent found");
}
function getK(st) {
  return st.X.reduce((a, p) => a * BigInt(p), 3n ** BigInt(st.c + 1));
}
function strictBudget(st, K, z, H, e, total) {
  const base = BigInt(Math.max(2097153, Math.min(H, 6*z-1)));
  const tail = 3n * ((1n << BigInt(e)) - 2n);
  const eps = 1n << 100n;
  const denom = base * tail * BigInt(SCALE) * eps;
  const lhs = denom / base + 8n * (denom / tail)
    + BigInt(total) * (denom / BigInt(SCALE)) + denom / eps;
  return lhs * (2n*K) < (2n*K-BigInt(st.D)) * denom;
}
function required(q) {
  return Math.floor((2*SCALE+q-2)/(q-1));
}
function covered(row, price) {
  return row.indices.reduce((sum,i)=>sum+price[i+1],row.j*price[0]);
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
  return null;
}
function successors(st,rows,z) {
  return rows.filter(t=>t.q>st.b && t.q<z && !excluded.has(t.q)).map(t=>({
    level:st.level-1, b:t.q, c:st.c-t.j, D:(BigInt(st.D)*(1n<<BigInt(t.k))).toString(),
    X:[...st.X.filter((x,i)=>!t.indices.includes(i)),t.q].sort((a,b)=>a-b)
  }));
}
function witness(st, maxZ=8192) {
  const K=getK(st);
  if(st.level<=0)return null;
  if(2n*K<=BigInt(st.D))return {terminal:true,children:[]};
  const maxH=16*maxZ;
  const rows=enumerate(st,maxH,st.c);
  const residue=enumerate(st,Math.max(maxH,maxZ),st.c+1).filter(t=>t.k===1&&t.j>0&&t.q%2097152===1);
  const zChoices=new Set([Math.max(2,st.b+1)]);
  for(const t of rows)if(t.q>=st.b&&t.q<maxZ)zChoices.add(t.q+1);
  for(const z of [...zChoices].filter(z=>z<=maxZ).sort((a,b)=>a-b)) {
    const e=legalExponent(z);
    for(const H of [Math.max(2,z-1),2*z,4*z,8*z,16*z]){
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
    w.z<2 || w.H<2 || w.e<2 || w.e>30 || w.scale!==SCALE ||
    w.costs.length!==st.X.length || BigInt(st.D)>2n*K ||
    [w.rate,...w.costs].some(p=>BigInt(p)*BigInt(w.H-1)<2n*BigInt(SCALE)))return false;
  for(let k=0;k<w.e;k++){const q=2**k-1;if(q>=w.z&&isPrime(q)&&!excluded.has(q))return false}
  const rows=enumerate(st,Math.max(w.H,w.z-1),st.c+1);
  for(const t of rows) {
    if(t.k===1 && t.j>=1 && Math.min(st.b+1,w.z)<=t.q && t.q<=Math.max(w.z-1,w.H) && t.q%2097152===1)return false;
    if(t.j<=st.c && t.q>=w.z && t.q<=w.H && (t.j>0||t.indices.length) &&
       BigInt(covered(t,[w.rate,...w.costs]))*BigInt(t.q-1)<2n*BigInt(SCALE))return false;
  }
  const total=st.c*w.rate+w.costs.reduce((x,y)=>x+y,0);
  if(!strictBudget(st,K,w.z,w.H,w.e,total))return false;
  return JSON.stringify(w.children)===JSON.stringify(successors(st,rows.filter(t=>t.j<=st.c),w.z));
}
function search(st) {
  for(const cap of [Math.max(512,st.b+1),Math.max(2048,st.b+1),Math.max(8192,st.b+1)]){
    const r=witness(st,cap);
    if(r){if(!check(st,r))throw Error("Invalid generated witness: "+JSON.stringify(st));return r;}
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
