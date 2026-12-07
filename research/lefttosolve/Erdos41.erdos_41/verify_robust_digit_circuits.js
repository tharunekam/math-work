// Node 18+. Exhaustive checks of trace re-use, nonsmooth wires and protected true sums.
"use strict";
function insist(x,label){if(!x)throw Error(label);}
function bits(x){let s=0;while(x){s+=x&1;x>>>=1;}return s;}
function gapHistogram(A){
  const map=new Map();for(let i=0;i<A.length;++i)for(let j=0;j<i;++j){
    const d=Math.abs(A[i]-A[j]);map.set(d,(map.get(d)||0)+1);
  }return map;
}
function auditCircuit(gates, output, J) {
  const full=(1<<J)-1;
  const nodes=[];
  for(const g of gates){
    const [kind,a,b]=g;
    let mask,ok;
    if(kind==="lit"){mask=1<<a;ok=x=>((x>>a)&1)===b;}
    else if(kind==="const"){mask=0;ok=()=>!!a;}
    else {
      const A=nodes[a],B=nodes[b]; mask=A.mask|B.mask;
      if(kind==="and")insist(!(A.mask&B.mask),"overlapping AND");
      ok=x=>kind==="and"?A.local.has(x&A.mask)&&B.local.has(x&B.mask):
        A.local.has(x&A.mask)||B.local.has(x&B.mask);
    }
    const local=new Set();for(let x=0;x<=full;++x)if(!(x&~mask)&&ok(x))local.add(x);
    nodes.push({kind,a,b,mask,local});
  }
  const root=nodes[output];
  const A=[];for(let x=0;x<=full;++x)if(root.local.has(x&root.mask))A.push(x);
  nodes.push({kind:"wrap",a:output,mask:full,local:new Set(A)});
  const hist=gapHistogram(A), g=Math.max(1,...hist.values());
  const w=2*gates.filter(x=>x[0]==="or").length, bitPairs=
    Array.from({length:J},(_,i)=>hist.get(1<<i)||0).reduce((a,b)=>a+b,0);
  insist(A.length<=Math.max(1,Math.min(2*g*(w+1),g*(w+1)+bitPairs)),"wire bound");
  const ext=new Map(),groups=new Map(),ones=new Set();
  function choose(id,x){
    const V=nodes[id], kid=k=>nodes[k].local.has(nodes[k].mask&x);
    if(V.kind==="and"){
      const next=[V.a,V.b].find(k=>nodes[k].local.size>1);
      insist(next!==undefined,"multivalued product");return choose(next,x);
    }
    insist(V.kind==="or"||V.kind==="wrap","terminal multivalued");
    const k=(V.kind==="wrap"||kid(V.a))?V.a:V.b;
    if(nodes[k].local.size>1)return choose(k,x);
    return {id,k};
  }
  if(A.length>1)for(const x of A){
    const {id,k}=choose(nodes.length-1,x), V=nodes[id], child=nodes[k];
    const out=x&~V.mask, free=V.mask&~child.mask, label=id+"/"+k;
    if(!ext.has(id))ext.set(id,new Set());ext.get(id).add(out);
    for(const local of V.local)insist(nodes.at(-1).local.has(out|local),"bad trace exterior");
    if(!groups.has(label))groups.set(label,new Set());groups.get(label).add(x);
    if(free&x){const bit=(free&x)&-(free&x);insist(A.includes(x^bit),"free-bit flip");ones.add(x);}
  }
  for(const s of ext.values())insist(s.size<=g,"exterior budget");
  for(const s of groups.values())insist(s.size<=2*g,"wire congestion");
  insist(ones.size<=bitPairs,"nonzero free completion");
  return {m:A.length,g,nonsmooth:ones.size,wireGroups:groups.size};
}
function ordinary3(T){
  const sums=new Set();for(let i=0;i<T.length;++i)for(let j=0;j<=i;++j)for(let k=0;k<=j;++k){
    let x=T[i]+T[j]+T[k];if(sums.has(x))return false;sums.add(x);
  }return true;
}
function protectedAudit(T,F){
  const S=T.concat(F), t=F.length, n=T.length;
  insist(ordinary3(T)&&new Set(S).size===S.length,"distinct ordinary parent");
  const pairs=new Map();
  for(let i=0;i<S.length;++i)for(let j=0;j<=i;++j){
    const d=S[i]+S[j];pairs.set(d,(pairs.get(d)||0)+1);
  }
  let bad=[],loops=0;const clean=[];
  for(let i=0;i<n;++i)for(let j=0;j<=i;++j)if(pairs.get(T[i]+T[j])>1){
    bad.push((1<<i)|(1<<j));if(i===j)++loops;
  }
  for(const f of F){
    const contaminated=new Set();
    for(const c of T)for(let i=0;i<n;++i)for(let j=0;j<=i;++j)
      if(T[i]+T[j]===f+c)contaminated.add(i+"/"+j);
    insist(contaminated.size<=1,"one-foreign-site ambiguity");
  }
  for(let mask=0;mask<1<<n;++mask)if(bad.every(edge=>(edge&mask)!==edge))clean.push(bits(mask));
  const max=Math.max(...clean), M=t+t*(t+1)/2, u=Math.max(0,n-t-4*t*(1+Math.cbrt(t)));
  insist(bad.length<=M&&max>=n-M&&(!u||max+1e-8>=u*u/(u+2*M)),"protected subset");
  return {bad:bad.length,loops,max};
}
function run(){
  let seed=65131;
  function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n);}
  const circuitStats={tested:0,models:0,oneGapLimit:0,nonsmoothUpperEndpoints:0,wireGroups:0};
  for(let c=0;c<380;++c){
    const J=3+rand(4), gates=[["const",0],["const",1]],scopes=[0,0];
    for(let i=0;i<J;++i)for(let b=0;b<2;++b){gates.push(["lit",i,b]);scopes.push(1<<i);}
    for(let j=0;j<15;++j){
      const a=rand(gates.length),b=rand(gates.length);
      const op=!(scopes[a]&scopes[b])&&rand(3)!==0?"and":"or";
      gates.push([op,a,b]);scopes.push(scopes[a]|scopes[b]);
    }
    for(let r=0;r<4;++r){
      const z=auditCircuit(gates,gates.length-1-r,J);
      ++circuitStats.tested;circuitStats.models+=z.m;circuitStats.oneGapLimit+=Number(z.g===1);
      circuitStats.nonsmoothUpperEndpoints+=z.nonsmooth;circuitStats.wireGroups+=z.wireGroups;
    }
  }
  let inputs=0,corrupt=0,withLoops=0,largest=0;
  const size=10;
  for(let m=0;m<1<<size;++m){
    const trueSites=[],other=[];
    for(let i=0;i<size;++i)((m>>i)&1?trueSites:other).push(i);
    if(!ordinary3(trueSites))continue;
    for(let s=0;s<1<<other.length;++s){
      const F=other.filter((_,i)=>(s>>i)&1);
      const a=protectedAudit(trueSites,F);++inputs;if(a.bad)++corrupt;
      if(a.loops)++withLoops;largest=Math.max(largest,a.bad);
    }
  }
  const planted=Array.from({length:12},(_,i)=>4**i);
  const F=[2*planted[4]-planted[1],planted[5]+planted[6]-planted[2],
    planted[1]+planted[7]-5,5,2*planted[3]-7,7];
  return {circuits:circuitStats,disjointTrueFalseInputs:inputs,inputsWithBadPairs:corrupt,
    inputsWithCorruptedMidpoints:withLoops,maxBadPairsOnSmallCube:largest,
    planted:{sites:planted.length,falsePositives:F.length,...protectedAudit(planted,F)}};
}
console.log(JSON.stringify(run(),null,2));