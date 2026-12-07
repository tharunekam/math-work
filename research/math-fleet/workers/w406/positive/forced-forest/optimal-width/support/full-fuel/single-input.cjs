"use strict";

// Optimize arithmetic histories in which each recipe consumes at most one
// ordinary support prime. The constants are the registered finite-43 state.
function primeForest(ceiling) {
  const marks=new Uint8Array(2+Math.floor(Math.sqrt(ceiling)));
  const small=[];
  for (let p=2;p<marks.length;p++) {
    if(marks[p])continue;
    small.push(p);
    for(let n=p*p;n<marks.length;n+=p)marks[n]=1;
  }
  const primality=new Map();
  function isPrime(n) {
    if(primality.has(n))return primality.get(n);
    let result=n>=2;
    for (const p of small) {
      if(p*p>n)break;
      if(n%p===0){ result=false; break; }
    }
    primality.set(n,result);
    return result;
  }
  const children=new Map(), parent=new Map(), stack=[1,13,19,31,43];
  while(stack.length) {
    const x=stack.pop();
    if(children.has(x))continue;
    const successors=[];
    for(let threes=0,seed=x;threes<=2;threes++,seed*=3) {
      for(let n=2*seed;n<=ceiling+1;n*=2) {
        const p=n-1;
        if(p<=43||p<=x||!isPrime(p))continue;
        if(parent.has(p))throw Error("Repeated unique input for "+p);
        parent.set(p,x);
        successors.push({p,threes});
        stack.push(p);
      }
    }
    children.set(x,successors);
  }
  return {children,roots:[13,19,31,43],primalityQueries:primality.size,
    primes:[...parent.keys()].sort((a,b)=>a-b)};
}

function solve(forest,bound) {
  // Each key is (number of events, number of threes used). Count every
  // feasible choice and retain the least Euler product exactly.
  const unit={n:1n,d:1n,count:1n,word:[]};
  const empty=()=>new Map([[0,unit]]);
  function add(out,length,cost,n,d,count,word) {
    if(length>46||cost>2)return;
    const key=length*3+cost, old=out.get(key);
    if(!old){out.set(key,{n,d,count,word});return;}
    const total=old.count+count;
    if(n*old.d<old.n*d)out.set(key,{n,d,count:total,word});
    else out.set(key,{n:old.n,d:old.d,count:total,word:old.word});
  }
  function attach(out,p,cost,tail){
    for(const [key,s]of tail){
      add(out,Math.floor(key/3)+1,cost+key%3,BigInt(p+1)*s.n,BigInt(p)*s.d,s.count,[p,...s.word]);
    }
  }
  // All children are larger than the input token. A reverse sweep composes
  // independent columns for every allowable suffix of each single token.
  const after=new Map();
  const order=[...forest.primes.filter(p=>p<=bound).reverse(),...forest.roots];
  for(const q of order) {
    const options=empty();
    for(const e of forest.children.get(q))if(e.p<=bound)attach(options,e.p,e.threes,after.get(e.p));
    after.set(q,options);
  }
  let table=empty();
  const layers=[table], columns=[];
  function combine(column, descriptor) {
    const result=new Map();
    for(const [ka,a] of table)for(const [kb,b] of column) {
      const len=Math.floor(ka/3)+Math.floor(kb/3),three=ka%3+kb%3;
      if(len<=46&&three<=2)add(result,len,three,a.n*b.n,a.d*b.d,a.count*b.count,a.word.concat(b.word));
    }
    table=result; layers.push(result); columns.push({column,...descriptor});
  }
  for(const q of forest.roots)combine(after.get(q),{seed:q});
  // A recipe with no ordinary input can be started independently. Each such
  // prime can enter only once, before any of its descendants is used.
  for(const e of forest.children.get(1))if(e.p<=bound){
    const choices=empty();
    attach(choices,e.p,e.threes,after.get(e.p));
    combine(choices,{root:e});
  }
  let depth=-1, best=null, rawDepth=-1;
  const full=[];
  for(const [key,state]of table){
    const length=Math.floor(key/3),remainingThree=2-key%3;
    rawDepth=Math.max(rawDepth,length);
    const n=8388608n*state.n,d=8889777n*state.d;
    if(length===46)full.push({remainingThree,count:String(state.count),minimum:[String(n),String(d)],nonterminal:n<d});
    if(n<d&&(length>depth||length===depth&&(!best||n*best.d<best.n*d))){
      depth=length;best={n,d,ps:state.word};
    }
  }
  function walkToken(q,length,cost) {
    if(length===0)return cost===0?[[]]:[];
    const results=[];
    for(const e of forest.children.get(q)){
      if(e.p>bound||e.threes>cost)continue;
      const key=(length-1)*3+cost-e.threes;
      if(!after.get(e.p).has(key))continue;
      for(const rest of walkToken(e.p,length-1,cost-e.threes))results.push([e.p,...rest]);
    }
    return results;
  }
  function columnWords(col,length,cost) {
    if(col.seed)return walkToken(col.seed,length,cost);
    if(length===0)return cost===0?[[]]:[];
    if(cost<col.root.threes)return [];
    return walkToken(col.root.p,length-1,cost-col.root.threes).map(t=>[col.root.p,...t]);
  }
  function backtrack(i,length,cost) {
    if(!i)return length===0&&cost===0?[[]]:[];
    const col=columns[i-1], out=[];
    for(const b of col.column.keys()){
      const lb=Math.floor(b/3),cb=b%3,la=length-lb,ca=cost-cb;
      if(la<0||ca<0||!layers[i-1].has(3*la+ca))continue;
      const before=backtrack(i-1,la,ca), additions=columnWords(col,lb,cb);
      for(const a of before)for(const rest of additions)out.push([...a,...rest]);
    }
    return out;
  }
  const fullHistories=[];
  const countFull=full.reduce((n,x)=>n+BigInt(x.count),0n);
  if(countFull<=16n)for(const row of full)for(const choice of backtrack(columns.length,46,2-row.remainingThree)){
    const ps=choice.sort((a,b)=>a-b), n=ps.reduce((a,p)=>a*BigInt(p+1),8388608n),d=ps.reduce((a,p)=>a*BigInt(p),8889777n);
    fullHistories.push({ps,nonterminal:n<d,ratio:[String(n),String(d)]});
  }
  if(countFull<=16n&&(BigInt(fullHistories.length)!==countFull||new Set(fullHistories.map(x=>x.ps.join())).size!==fullHistories.length))throw Error("Word reconstruction disagreement");
  return {bound,fullHistories,maximum_nonterminal_depth:depth,maximum_depth:rawDepth,
    minimum_ratio_at_depth:[String(best.n),String(best.d)],
    maximizing_word:best.ps.slice().sort((a,b)=>a-b),full:full.sort((a,b)=>a.remainingThree-b.remainingThree)};
}

function main() {
  const bound=274842779647;
  const forest=primeForest(bound);
  const before=solve(forest,bound-1),at=solve(forest,bound);
  if(before.maximum_nonterminal_depth!==45||at.maximum_nonterminal_depth!==46)throw Error("Threshold mismatch");
  console.log(JSON.stringify({class:"At most one ordinary input factor per recipe, with the original two threes and 46 fuel. All prefix ratios must stay strictly below one.",
    initial_ratio:[8388608,8889777],threshold:bound,individual_prime_nodes:forest.primes.length,
    exact_primality_queries:forest.primalityQueries,before,at},null,2));
}

if (require.main === module) main();
module.exports = {primeForest,solve};
