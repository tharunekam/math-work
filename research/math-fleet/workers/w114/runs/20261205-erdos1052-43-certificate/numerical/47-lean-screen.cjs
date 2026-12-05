"use strict";
const fs=require("node:fs"),lib=require("./high_horizon.cjs"),{Reader}=require("./47-replay.cjs");
const small=[];for(let p=3;p<=499;p+=2)if(small.every(q=>p%q!==0))small.push(p);
const prim=small.reduce((t,p)=>t*BigInt(p),1n),bound=1n<<128n,cache=new Map();
function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a;}
function power(a,e,q){let x=1n;for(;e;e>>=1n,a=a*a%q)if(e&1n)x=x*a%q;return x;}
function retained(q) {
  if(cache.has(q))return cache.get(q);
  const yes=q>1n && !(q>499n&&gcd(q,prim)!==1n) && !(q<bound &&
    ((q>2n&&power(2n,q-1n,q)!==1n)||(q>3n&&power(3n,q-1n,q)!==1n)));
  cache.set(q,yes);return yes;
}
function bounded(xs,cap){
  const sets=[{p:1n,ids:[]}];
  for(let i=0;i<xs.length;++i){
    const n=sets.length;
    for(let j=0;j<n;++j){
      const v=sets[j].p*BigInt(xs[i]);
      if(v<=cap)sets.push({p:v,ids:[...sets[j].ids,i]});
    }
  }
  return sets;
}
function rows(st,H){
  const ts=[];
  for(const sub of bounded(st.X,(H+1n)/2n)){
    for(let j=0,p=sub.p;j<=st.c;++j,p*=3n){
      for(let k=1,v=2n*p;v<=H+1n;++k,v*=2n)if(retained(v-1n))ts.push({q:v-1n,j,k,indices:sub.ids});
    }
  }
  return ts.sort((a,b)=>a.q<b.q?-1:a.q>b.q?1:0);
}
function residue(st,H){
  const extra=[];
  for(const sub of bounded(st.X,(H+1n)/6n)){
    for(let j=1,v=6n*sub.p;j<=st.c+1&&v<=H+1n;++j,v*=3n){
      const q=v-1n;if(q>BigInt(st.b)&&(q&2097151n)===1n&&retained(q))extra.push(q);
    }
  }
  return extra;
}
function proofHint(q){
  for(const b of [5n,7n,11n,13n,17n,19n,23n,29n,31n,37n])
    if(q>b&&power(b,q-1n,q)!==1n)return {fermat_base:b.toString()};
  for(let f=3n;f<=200001n&&f*f<=q;f+=2n)if(q%f===0n)return {divisor:f.toString()};
  return {needs_hint:true};
}
function screen(packet) {
  let strictRows=[],looseRows=[];
  const strict=new Reader(packet,null,(s,h)=>(strictRows=lib.primeRows(s,h)));
  const loose=new Reader(packet,null,(s,h)=>(looseRows=rows(s,h)));
  const stack=[{st:{level:45,b:47,c:1,D:"268435456",X:[13,19,31,43,47]},parentZ:null}];
  const differences=new Map(),counts={nodes:0,nonterminal:0,rows_with_extra:0,fanout_mismatches:0,
    shape_mismatches:0,budget_failures:0,price_failures:0,residue_failures:0};
  function record(q,cause,state){
    const key=q.toString();
    if(!differences.has(key))differences.set(key,{q:key,uses:{},example:state,hint:proofHint(q)});
    const u=differences.get(key).uses;u[cause]=(u[cause]??0)+1;
  }
  while(stack.length){
    const {st,parentZ}=stack.pop(),a=strict.step(st,parentZ),b=loose.step(st,parentZ);++counts.nodes;
    if(a.terminal)continue;++counts.nonterminal;
    const H=BigInt(b.H),z=BigInt(b.z),sc=BigInt(b.scale),prices=[b.rate,...b.costs].map(BigInt),twice=2n*lib.K(st);
    const strictSet=new Set(strictRows.map(t=>t.q)),looseSet=new Set(looseRows.map(t=>t.q));
    const extra=looseRows.filter(t=>!strictSet.has(t.q)),vanished=strictRows.filter(t=>!looseSet.has(t.q));
    if(extra.length||vanished.length)++counts.rows_with_extra;
    for(const t of extra)record(t.q,"additional_in_horizon",st);
    for(const t of vanished)record(t.q,"removed_from_horizon",st);
    const same=JSON.stringify(a.children)===JSON.stringify(b.children);
    if(!same){
      ++counts.fanout_mismatches;
      for(const t of [...extra,...vanished])if(t.q>BigInt(st.b)&&t.q<z)record(t.q,"child",st);
    }
    if(a.z!==b.z||a.H!==b.H||a.e!==b.e||a.scale!==b.scale)++counts.shape_mismatches;
    if(!lib.budget(st,twice,sc,z,H,b.e,prices)){
      ++counts.budget_failures;for(const t of extra)if(t.q>=z)record(t.q,"budget_input",st);
    }
    let bad=false;
    for(const t of looseRows){
      if(t.q<z||(!t.j&&!t.indices.length))continue;
      const paid=t.indices.reduce((v,i)=>v+prices[i+1],BigInt(t.j)*prices[0]);
      if(paid*(t.q-1n)<2n*sc){bad=true;record(t.q,"price",st);}
    }
    if(bad)++counts.price_failures;
    const forbidden=residue(st,H>z-1n?H:z-1n);
    if(forbidden.length){++counts.residue_failures;for(const q of forbidden)record(q,"residue",st);}
    for(let i=a.children.length-1;i>=0;--i)stack.push({st:a.children[i],parentZ:a.z});
  }
  return {counts,retained_predicate:"q>1, gcd(q,product of odd primes <=499)=1 for q>499, Fermat bases 2 and 3 for q<2^128",distinct_differences:[...differences.values()],strict_position:strict.position(),loose_position:loose.position()};
}
module.exports={screen};
if(require.main===module){
  const packet=JSON.parse(fs.readFileSync(process.argv[2],"utf8")),result=screen(packet);
  if(process.argv[3])fs.writeFileSync(process.argv[3],JSON.stringify(result)+"\n");
  console.log(JSON.stringify({counts:result.counts,distinct_differences:result.distinct_differences.length}));
  const c=result.counts;
  if(c.nodes!==369516||c.fanout_mismatches||c.shape_mismatches||c.budget_failures||c.price_failures||c.residue_failures)process.exitCode=2;
}
