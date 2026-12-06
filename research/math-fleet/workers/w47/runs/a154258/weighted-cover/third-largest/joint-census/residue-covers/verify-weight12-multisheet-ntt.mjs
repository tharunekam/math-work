import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {resolve} from "node:path";
import {fileURLToPath} from "node:url";
const phaseSets=[[ [0,2],[2,0],[0,4],[4,0] ],[ [2,2],[2,4],[4,2],[4,4] ]];
let sheets=[0,1,2,3];
function phasesOf(parity) { return sheets.flatMap(q=>phaseSets[parity].map(([a,b])=>[(a+3*(q>>1))%6,(b+3*(q&1))%6])); }
const read = name => JSON.parse(readFileSync(new URL(name,import.meta.url),"utf8"));
function commonPhaseBounds(periods,cutoff){
 const cells=[phasesOf(0),phasesOf(1)],out={};
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 for(const [key,T] of Object.entries(periods)){
  const d=T/gcd(T,6);if(d>cutoff)continue;const p=BigInt(key),F=[0n,1n];for(let i=2;i<=6*d+6;i++)F.push((F[i-1]+F[i-2])%p);
  const caps=cells.map(block=>{const table=new Map;let cap=0;for(const [a,b] of block){const A=new Map,B=new Map;for(let u=0;u<d;u++){const x=F[a+6*u],y=F[b+6*u]**2n%p;A.set(x,(A.get(x)||0)+1);B.set(y,(B.get(y)||0)+1)}
    for(const [x,i] of A)for(const [y,j] of B){const v=(x+y)%p,n=(table.get(v)||0)+i*j;table.set(v,n);if(n>cap)cap=n;}}
  return cap;});out[key]={d,caps};
 }return out;
}
function commonCensus(q,model,periods,small){
 const gcd=(a,b)=>b?gcd(b,a%b):a,rt=x=>{let k=BigInt(Math.floor(Number(x)**(1/3)));while((k+1n)**3n<=x)k++;while(k**3n>x)k--;return k;};
 const min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
 const analytic=(T,p)=>{const d=BigInt(T/gcd(T,6)),h=BigInt(T/gcd(T,2)),g=gcd(Number(h),2);
  const cap=min(2n*h,max(rt(864n*BigInt(g*g)*h*h),48n*h*h/p));
  return {d:Number(d),caps:(T%3===0?[min(6n*d,cap),min(4n*d,cap)]:[4n*cap,4n*cap]).map(x=>Number(x)*sheets.length)};
 };
 const rows={};
 for(const [m,case_] of Object.entries(model.cases)){
  const M=BigInt(m),total=4n*BigInt(sheets.length)*M*M,sums=[0n,0n],pieces={};
  const add=(key,col,n)=>{const d=BigInt(col.d),factor=BigInt(n)*(M/d)**2n;if(M%d)throw Error("nondivisor");const values=col.caps.map(x=>BigInt(x)*factor);for(let j=0;j<2;j++)sums[j]+=values[j];pieces[key]=values.map(String);};
  for(const p of case_.ps)add(p,small[p]||analytic(periods[p],BigInt(p)),1);
  for(const i of q.cases[m].groups){const g=model.parts[i];if(g.free)add('T'+g.true_period,analytic(g.true_period,BigInt(g.min_bound+1)),g.free);}
  rows[m]={m:+m,sums:sums.map(String),total:String(total),pieces};
 }
 return rows;
}

function targetedCore(K,parity,ps,T,required,nodelimit=5000,timeout=60000){
  const phases=phasesOf(parity),N=phases.length*K*K,cols=[];
  for(const key of ps){
    const p=BigInt(key),F=[0n,1n];
    for(let i=2;i<6*K+6;i++)F.push((F[i-1]+F[i-2])%p);
    const labels=new Map(),C = new Uint32Array(N);let t=0,z=0;
    for(const [a,b] of phases) for(let i=0;i<K;i++)for(let j=0;j<K;j++){
      const v=(F[a+6*i]+F[b+6*j]*F[b+6*j])%p;let c=labels.get(v);
      if(c===undefined){c=t++;labels.set(v,c)} C[z++]=c;
    }
    cols.push({key,C,width:t});
  }
  let start=Date.now(),nodes=0,tight=0,branches=0,smallest=Infinity,deepest=0,delever=[];
  const active=cols.map((x,i)=>i),initial=Uint32Array.from({length:N},(_,i)=>i);
  function go(ids,alive,depth){
    if(++nodes>nodelimit||Date.now()-start>timeout)return null;
    deepest=Math.max(deepest,depth);
    const n=ids.length,lists=[],cand=[];if(n<=required)return false;let sum=0;
    for(const k of alive){const {C,width}=cols[k],freq=new Uint32Array(width);let cap=0;
      for(const idx of ids){const t=++freq[C[idx]];if(t>cap)cap=t}
      sum+=cap;lists.push({k,freq,cap});}
    const instant=n-sum;if(instant>required){smallest=Math.min(smallest,instant);return true;}
    if(!alive.length)return false;
    for(const item of lists){let dangerous=0;const minimum=item.cap+instant-required;for(const f of item.freq)if(f>=minimum&&f>0)dangerous++;
      const rank=minimum<=0?1e8+item.freq.length+(1-item.cap/n):dangerous+1/(1+item.cap);cand.push({item,dangerous,minimum,rank});}
    cand.sort((a,b)=>a.rank-b.rank);const {item,dangerous,minimum}=cand[0];
    const rest=alive.filter(k=>k!==item.k),C=cols[item.k].C, choices=[]; for(let c=0;c<item.freq.length;c++)if(item.freq[c]>0&&item.freq[c]>=minimum)choices.push(c);
    choices.sort((a,b)=>item.freq[b]-item.freq[a]);
    tight++;branches+=choices.length;if(depth===0)delever=[cols[item.k].key,instant,choices.length];
    for(const c of choices){const next=new Uint32Array(n-item.freq[c]);let j=0;for(const i of ids)if(C[i]!==c)next[j++]=i;const out=go(next,rest,depth+1);if(out!==true)return out;}
    return true;
  }
  const verdict=go(initial,active,0);return {K,parity,ps,required,verdict,nodes,tight,branches,smallest,deepest,root:delever,elapsed:Date.now()-start,N};
}
function verify(input) {
  sheets=input.sheets??[0,1,2,3];assert(sheets.length&&new Set(sheets).size===sheets.length&&sheets.every(x=>Number.isInteger(x)&&x>=0&&x<=3));
  const lookup=read("weight12-small-windows/recognized-true-periods.json");
  const unknown=Array.from({length:6},(_,i)=>read("weight12-unknown-support/parts-"+i+".json")).flat();
  assert.equal(unknown.length,586);
  const cases=input.cases, periods=Object.fromEntries(Object.entries(lookup).filter(([key,T])=>cases.some(row=>6*row.M%T===0)));
  const parts=unknown.map(g=>({true_period:g.period,free:g.free,min_bound:g.cutoff}));
  const models={},quotas={};
  for(const {M} of cases){
    models[M]={ps:Object.keys(periods).filter(key=>6*M%periods[key]===0)};
    quotas[M]={groups:parts.flatMap((g,i)=>6*M%g.true_period===0?[i]:[])};
  }
  const caps=commonPhaseBounds(periods,input.cutoff);
  if(input.ntt) {
    assert.deepEqual(sheets,[0,1,2,3]);
    for(const [p,T,d,a,b] of readFileSync(input.ntt,"utf8").trim().split("\n").map(row=>row.trim().split(/\s+/).map(Number))){
      if(!(p in periods))continue;
      assert.equal(T,periods[p]);assert([d,a,b].every(Number.isSafeInteger)&&d>0&&a>0&&b>0);
      if(caps[p])assert.deepEqual(caps[p],{d,caps:[a,b]});
      caps[p]={d,caps:[a,b]};
    }
  }
  const sums=commonCensus({cases:quotas},{cases:models,parts},periods,caps);
  const receipts=[];
  for(const {M,K,parity,expected_nodes} of cases){
    assert(Number.isSafeInteger(M)&&Number.isSafeInteger(K)&&K>0&&M%K===0);
    assert(parity===0||parity===1);
    const n=4*sheets.length*K*K,core=models[M].ps.filter(p=>6*K%periods[p]===0),sum=sums[M];
    const outside=BigInt(sum.sums[parity])-core.reduce((a,p)=>a+BigInt(sum.pieces[p][parity]),0n);
    const required=Number(outside*BigInt(n)/BigInt(sum.total));
    const r=targetedCore(K,parity,core,periods,required,input.node_limit,input.timeout??Infinity);
    if(input.explore && r.verdict!==true){receipts.push({M,K,parity,required,nodes:r.nodes,verdict:r.verdict,elapsed:r.elapsed});continue;}
    assert.equal(r.verdict,true,"M="+M+" parity="+parity);
    if(expected_nodes!==undefined)assert.equal(r.nodes,expected_nodes);
    const absolute=BigInt(required+1)*BigInt(M/K)**2n-outside;
    assert(absolute>0n);receipts.push({M,K,parity,required,nodes:r.nodes,depth:r.deepest,
      outside:String(outside),total:sum.total,minimum_survivors:String(absolute)});
  }
  return receipts;
}
export {verify};
if(process.argv[1]&&fileURLToPath(import.meta.url)===resolve(process.argv[1])){
  const results=verify(JSON.parse(readFileSync(process.argv[2],"utf8")));
  console.log(JSON.stringify(results,null,2));
}
