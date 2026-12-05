"use strict";
const min=(a,b)=>a<b?a:b, max=(a,b)=>a>b?a:b, ceil=(a,b)=>(a+b-1n)/b;
function scratchRows(rows,z,H,scale){
  const edges=[];
  const seen=new Set();
  for(const t of rows){
    if(t.q<z||t.q>H||(!t.j&&!t.indices.length))continue;
    const idx=t.indices.map(i=>i+1),key=t.j+":"+idx.join(",");
    if(seen.has(key))continue;
    seen.add(key);
    edges.push({j:t.j,idx,target:ceil(2n*scale,t.q-1n)});
  }
  return edges;
}
function paid(t,p){let v=BigInt(t.j)*p[0];for(const i of t.idx)v+=p[i];return v;}
function greedy(mode,n,floor,edges) {
  const p=Array(n).fill(floor);
  if(mode===0)return p;
  for(const e of edges){
    const amount=paid(e,p),want=e.target;
    if(amount>=want)continue;
    const difference=want-amount;
    if(mode===1){
      const a=ceil(want,BigInt(e.j+e.idx.length));
      if(e.j)p[0]=max(p[0],a);
      for(const i of e.idx)p[i]=max(p[i],a);
    } else if(mode===4){
      const add=ceil(difference,BigInt(e.j+e.idx.length));
      if(e.j)p[0]+=add;
      for(const i of e.idx)p[i]+=add;
    } else {
      let idx;
      if(mode===2)idx=e.idx.length?e.idx[e.idx.length-1]:0;
      else if(mode===3)idx=e.idx.length?e.idx[0]:0;
      else if(mode===5)idx=e.j?0:e.idx[e.idx.length-1];
      else {
        const ids=e.j?[0,...e.idx]:e.idx;
        idx=ids[0];for(const i of ids)if(p[i]>=p[idx])idx=i;
      }
      p[idx]+=ceil(difference,BigInt(idx===0?e.j:1));
    }
  }
  return p;
}

const excluded=new Set([23n,137n,547n]);
function rawRank(st,z,H) {
  const b=BigInt(st.b),parts=[1n];
  for(const f of st.X.map(BigInt)){
    const n=parts.length;
    for(let i=0;i<n;++i){const v=parts[i]*f;if(2n*v<=H+1n)parts.push(v);}
  }
  let rank=0, next=H+1n;
  for(const p of parts){
    for(let j=0,t=p;j<=st.c;++j,t*=3n){
      for(let a=2n*t;a<=H+1n;a*=2n){
        const q=a-1n;if(q<=b)continue;if(q<z)++rank;else if(q<next)next=q;
      }
    }
  }
  return {rank,next};
}
function exponent(z){return [2,3,5,7,13,17,19,31,61,89,107,127,521].find(k=>(1n<<BigInt(k))-1n>=z);}
function plan(st,w,lib) {
  const z=BigInt(w.z),H=BigInt(w.H),sc=BigInt(w.scale),twice=2n*lib.K(st),gap=twice-BigInt(st.D);
  const rows=lib.primeRows(st,H),b=BigInt(st.b),raw=rawRank(st,z,H);
  const nextPrime=rows.find(t=>t.q>b&&t.q>=z&&!excluded.has(t.q))?.q??(H+1n);
  const edges=scratchRows(rows,z,H,sc),floor=ceil(2n*sc,H-1n),n=st.X.length+1;
  const expected=[1024n,4n*(b+1n),ceil(128n*BigInt(st.X.length+st.c+1)*twice,gap)].reduce(max);
  const bits=Math.max(24,ceil(twice,gap).toString(2).length+23);
  if(sc!==(1n<<BigInt(bits)))throw Error("unexpected scale");
  if(H%expected!==0n)throw Error("unexpected horizon");
  const hmul=H/expected;
  if(raw.next<z||nextPrime<z||nextPrime>H+1n)throw Error("bad moved cutoff");
  const hcode=[1n,16n,256n].indexOf(hmul);
  if(hcode<0)throw Error("unrepresented horizon multiplier");
  let mode=3,prices=[w.rate,...w.costs].map(BigInt);
  for(let k=1;k<=3;++k){
    const p=greedy(k,n,floor,edges);
    if(edges.every(t=>paid(t,p)>=t.target)&&lib.budget(st,twice,sc,z,H,w.e,p)){prices=p;mode=k-1;break;}
  }
  // Raising z to either next possible event keeps its complete child set and can only improve the budget.
  for(const zp of [raw.next,nextPrime]){
    if(!lib.budget(st,twice,sc,zp,H,exponent(zp),prices))throw Error("budget after moving cutoff");
  }
  if(edges.some(t=>paid(t,prices)<t.target)||prices.some(p=>p<floor))throw Error("price certificate");
  return {degree:w.children.length,rank:raw.rank,mode,hcode,
    literal:mode===3?prices.slice(st.c?0:1).map(p=>(p-floor).toString()):null,
    z:w.z,H:w.H,e:w.e,enext:exponent(nextPrime),rnext:exponent(raw.next),
    nextPrime:nextPrime.toString(),nextRaw:raw.next.toString(),bits};
}
function direct(st,w,K,parentZ) {
  const z=BigInt(w.z),b=BigInt(st.b),H=BigInt(w.H),twice=2n*K(st),gap=twice-BigInt(st.D);
  if(z===b+1n)return [0];if(z===H)return [1];if(parentZ&&z===BigInt(parentZ))return [2];
  const child=w.children[w.children.length-1];
  if(!child||BigInt(child.b)+1n!==z)return [4,z.toString()];
  let k=0,j=0,x=z;
  while((x&1n)===0n){++k;x>>=1n;}
  while(x%3n===0n){++j;x/=3n;}
  let mask=0n;
  for(let i=0;i<st.X.length;++i){const p=BigInt(st.X[i]);if(x%p===0n){mask|=1n<<BigInt(i);x/=p;}}
  if(x!==1n||j>st.c)return [4,z.toString()];
  const factor=z>>BigInt(k),pred=Math.max(1,ceil(twice,gap*factor).toString(2).length);
  return [3,Number(mask),k-pred,j,k];
}
module.exports={plan,rawRank,greedy,scratchRows,direct};
