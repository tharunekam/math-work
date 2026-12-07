// Model and original attribution in README.md. Prime ceilings are less than 2^32.
"use strict";

function generateForest(cap) {
  const small = [];
  const sieve = new Uint8Array(Math.ceil(Math.sqrt(cap + 1)) + 1);
  for (let n = 2; n < sieve.length; n++) {
    if (sieve[n]) continue;
    small.push(n);
    for (let t = n * n; t < sieve.length; t += n) sieve[t] = 1;
  }
  let tests = 0;
  function prime(n) {
    tests++;
    for (const f of small) {
      if (f * f > n) return true;
      if (n % f === 0) return n === f;
    }
    return true;
  }
  const heap = [];
  function push(row) {
    let i = heap.length;
    heap.push(row);
    while (i > 0) {
      const parent = (i - 1) >> 1;
      if (heap[parent].p <= row.p) break;
      heap[i] = heap[parent];
      i = parent;
    }
    heap[i] = row;
  }
  function pop() {
    const row = heap[0], end = heap.pop();
    if (!heap.length) return row;
    let i = 0;
    while (2 * i + 1 < heap.length) {
      let child = 2 * i + 1;
      if (child + 1 < heap.length && heap[child + 1].p < heap[child].p) child++;
      if (heap[child].p >= end.p) break;
      heap[i] = heap[child]; i = child;
    }
    heap[i] = end;
    return row;
  }
  function propose(product, parents, mask, cost, size) {
    for (let j = 0, seed = product; cost+j <= 2 && 2*seed <= cap+1; j++, seed *= 3) {
      for (let k = 1, m = 2*seed; m <= cap+1; k++, m *= 2) {
        const p = m - 1;
        if (p <= 43 || !prime(p)) continue;
        push({p, mask, parents: parents.slice(), cost: cost+j, size: size+1, k, j});
      }
    }
  }
  const available = [], origins = [], nodes = new Map();
  const born = p => { const bit = 1n << BigInt(origins.length); origins.push(p); return bit; };
  propose(1, [], 0n, 0, 0);
  for (const p of [13,19,31,43]) push({p, parents: [], cost: 0, size: 0});
  while (heap.length) {
    const cur = pop();
    const {p} = cur;
    if (nodes.has(p)) throw Error("Nonunique prime recipe " + p);
    if (!cur.parents.length) cur.mask = born(p);
    nodes.set(p, cur);
    const parents=[p];
    function extend(first, product, mask, cost, size) {
      propose(product, parents, mask, cost, size);
      const upper = Math.floor((cap+1)/(2*product));
      for (let i=first;i<available.length;i++) {
        const r=available[i];
        if(r.p>upper)break;
        if(cost+r.cost>2 || (mask&r.mask)!==0n)continue;
        parents.push(r.p);
        extend(i+1, product*r.p, mask|r.mask, cost+r.cost, size+r.size);
        parents.pop();
      }
    }
    extend(0,p,cur.mask,cur.cost,cur.size);
    available.push(cur);
  }
return {nodes,origins,tests};
}
function optimalForest(rows, ceiling, origins) {
  const byLabel = new Map(), bestTree = new Map();
  const unit = {size:0, a:1n, b:1n, ways:1n, ends:[]};
  function gcd(a,b) { while (b) { const r=a%b; a=b; b=r; } return a; }
  function simpler(a,b) { const d=gcd(a,b); return [a/d,b/d]; }
  function cheaper(x,y) { return x.a*y.b < y.a*x.b; }
  for (const [p,k,j,parents,mask,cost,size] of rows) {
    if (p>ceiling) break;
    let a = size ? BigInt(p+1) : 1n, b = size ? BigInt(p) : 1n;
    let verifiedMask=parents.length?0:mask,verifiedSize=size?1:0,verifiedCost=j;
    let product=2n**BigInt(k)*3n**BigInt(j);
    for (const q of parents) {
      const child=byLabel.get(q);
      if (!child || (verifiedMask & child.mask)) throw Error("Shared or missing ancestry "+p);
      product*=BigInt(q); a*=child.a;b*=child.b;
      verifiedMask|=child.mask;verifiedSize+=child.size;verifiedCost+=child.cost;
    }
    if (size && (product!==BigInt(p+1)||verifiedMask!==mask||verifiedSize!==size||verifiedCost!==cost)) {
      throw Error("Inconsistent factor recipe "+p);
    }
    [a,b]=simpler(a,b);
    const t={p,mask,size,cost,a,b,ways:1n};
    byLabel.set(p,t);
    if (!size) continue;
    const key=3*mask+cost, saved=bestTree.get(key);
    if(!saved || size>saved.size) bestTree.set(key,t);
    else if(size===saved.size) {
      const ways=saved.ways+1n;
      if(cheaper(t,saved)){t.ways=ways;bestTree.set(key,t);}
      else saved.ways=ways;
    }
  }
  const groups=Array.from({length:origins.length},()=>[]);
  for(const t of bestTree.values()){
    let bits=t.mask;
    while(bits){
      const bit=bits&-bits;
      groups[31-Math.clz32(bit)].push(t);
      bits^=bit;
    }
  }
  const memo=new Map();
  function solve(mask,budget) {
    if (!mask) return unit;
    const key=3*mask+budget,known=memo.get(key);
    if(known)return known;
    const bit=mask&-mask,i=31-Math.clz32(bit);
    let top=solve(mask^bit,budget);
    for(const t of groups[i]) {
      if(t.cost>budget || (mask&t.mask)!==t.mask)continue;
      const rest=solve(mask^t.mask,budget-t.cost), size=t.size+rest.size;
      if(size<top.size)continue;
      const opt={size,a:t.a*rest.a,b:t.b*rest.b,ways:t.ways*rest.ways,ends:[...rest.ends,t.p]};
      if(size>top.size){top=opt;continue;}
      const ways=top.ways+opt.ways;
      top=cheaper(opt,top)?{...opt,ways}:{...top,ways};
    }
    memo.set(key,top);return top;
  }
  const best=solve((1<<origins.length)-1,2),seen=new Set(),lookup=new Map(rows.map(r=>[r[0],r]));
  function collect(p){if(seen.has(p))throw Error("Duplicate label");if(p<=43)return;seen.add(p);for(const q of lookup.get(p)[3])collect(q);}
  best.ends.forEach(collect);
  const word=[...seen].sort((a,b)=>a-b);
  if(word.length!==best.size)throw Error("Length discrepancy");
  let scale=2n**24n,remain=2;const support=new Set([13,19,31,43]),trace=[];
  let eNum=1n,eDen=1n;
  for(const p of word) {
    const [,k,j,parents]=lookup.get(p);
    if(j>remain||parents.some(q=>!support.has(q)))throw Error("Replay error");
    remain-=j;scale*=2n**BigInt(k);
    parents.forEach(q=>support.delete(q));support.add(p);
    const twiceK=6n*3n**BigInt(remain)*[...support].reduce((a,q)=>a*BigInt(q),1n);
    eNum*=BigInt(p+1);eDen*=BigInt(p);
    if(scale*17779554n*eDen!==twiceK*(2n**24n)*eNum)throw Error("Euler invariant");
    trace.push({p,k,j,parents,scale:String(scale),twiceK:String(twiceK),nonterminal:scale<twiceK});
  }
  const [aa,bb]=simpler(best.a,best.b);
  if(aa*eDen!==bb*eNum)throw Error("Minimum ratio mismatch");
  return {ceiling,reachable:byLabel.size-4,treeClasses:bestTree.size,dpStates:memo.size,
    max:best.size,maximizerCount:String(best.ways),minimumEuler:[String(aa),String(bb)],nonterminal:(2n**24n)*aa<17779554n*bb,
    ends:best.ends,word,trace};
}
function allExtremizers(rows, cap, origins) {
  const groups = Array.from({length: origins.length}, () => []);
  const forest = new Map();
  for (const row of rows) {
    const [p,k,j,parents,mask,cost,size] = row;
    if (p > cap) break;
    forest.set(p, row);
    if (!size) continue;
    const i = 31 - Math.clz32(mask & -mask);
    groups[i].push({p,mask,cost,size});
  }
  const memo = new Map();
  function best(mask, cost) {
    if (mask===0) return 0;
    const key=mask*3+cost;
    if (memo.has(key)) return memo.get(key);
    const bit=mask&-mask, group=groups[31-Math.clz32(bit)];
    let value=best(mask^bit,cost);
    for(const n of group){
      if((n.mask&mask)!==n.mask||n.cost>cost) continue;
      value=Math.max(value,n.size+best(mask^n.mask,cost-n.cost));
    }
    memo.set(key,value);return value;
  }
  const solutions=[];
  function enumerate(mask,cost,ends){
    if(!mask){solutions.push(ends);return;}
    const top=best(mask,cost),bit=mask&-mask, group=groups[31-Math.clz32(bit)];
    if(best(mask^bit,cost)===top) enumerate(mask^bit,cost,ends);
    for(const n of group){
      if((n.mask&mask)!==n.mask||n.cost>cost) continue;
      if(n.size+best(mask^n.mask,cost-n.cost)===top) enumerate(mask^n.mask,cost-n.cost,[...ends,n.p]);
    }
  }
  const full=(1<<origins.length)-1,length=best(full,2);
  enumerate(full,2,[]);
  return solutions.map(ends=>{
    const chosen=new Set();
    function add(p){if(p<=43)return;if(chosen.has(p))throw Error("Repeated label");chosen.add(p);forest.get(p)[3].forEach(add);}
    ends.forEach(add);
    const word=[...chosen].sort((a,b)=>a-b);
    if(word.length!==length)throw Error("Incorrect support depth");
    const live=new Set([13,19,31,43]);let c=2,D=2n**24n,firstTerminal=null;
    for(const p of word){const [,k,j,parents]=forest.get(p);
      if(j>c||parents.some(q=>!live.has(q)))throw Error("Bad reconstructed history");
      c-=j;D*=2n**BigInt(k);parents.forEach(q=>live.delete(q));live.add(p);
      const twiceK=6n*3n**BigInt(c)*[...live].reduce((a,q)=>a*BigInt(q),1n);
      if(D>=twiceK&&firstTerminal===null)firstTerminal=p;
    }
    return {ends,word,firstTerminal};
  });
}

if (require.main === module) {
  const cap = Number(process.argv[2] ?? 4115825761);
  if (!Number.isSafeInteger(cap) || cap < 47 || cap >= 2**32) {
    throw Error("Supply an integer prime ceiling between 47 and 2^32.");
  }
  const graph = generateForest(cap);
  if (graph.origins.length >= 31) throw Error("Origin mask exceeds the supported integer representation");
  const rows = [...graph.nodes].map(([p,row]) => [p,row.k ?? 0,row.j ?? 0,row.parents,
    Number(row.mask),row.cost,row.size]);
  const below = optimalForest(rows,cap-1,graph.origins);
  const attained = optimalForest(rows,cap,graph.origins);
  const answer = {ceiling:cap,origins:graph.origins,primeTests:graph.tests,primeLabels:rows.length-4,
    rowSHA256:require("node:crypto").createHash("sha256").update(JSON.stringify(rows)+"\n").digest("hex"),
    below,attained};
  if (BigInt(attained.maximizerCount) <= 128n) {
    answer.extremizers=allExtremizers(rows,cap,graph.origins);
    if (BigInt(answer.extremizers.length)!==BigInt(attained.maximizerCount)) throw Error("Maximum-forest count mismatch");
    answer.nonterminalExtremizers=answer.extremizers.filter(r=>r.firstTerminal===null).length;
  }
  process.stdout.write(JSON.stringify(answer,null,2)+"\n");
}
module.exports = {generateForest,optimalForest,allExtremizers};
