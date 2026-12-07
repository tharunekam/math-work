#!/usr/bin/env node
"use strict";

// Reconstruct the predecessor of every original 47-stream edge and every
// edge in the exact least-support outer witness. Prices come from the W114
// decoder; this verifier considers the support, scale, remaining threes
// and level. Large primes use complete Lucas certificates.
const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const work = path.resolve(process.argv[2] || ".");
const workers = path.join(work, "research/math-fleet/workers");
const w114 = path.join(workers, "w114/runs/20261205-erdos1052-43-certificate/numerical");
const forest = path.join(workers, "w406/positive/forced-forest");
const read = (file, hash) => {
  const data = fs.readFileSync(file);
  if (hash && crypto.createHash("sha1").update("blob "+data.length+"\0").update(data).digest("hex") !== hash)
    throw Error("Unexpected input "+file);
  return data.toString("utf8");
};
const json = (file, hash) => JSON.parse(read(file,hash));
const file = name => path.join(w114,name);
read(file("47-degree-replay.cjs"), "901a5273ac2c776c8e0540cbc5f5921e53c18df6");
read(file("high_horizon.cjs"), "3c539a1ed30c7160924bae83f4bbadab5a916f3f");
read(file("high47.cjs"), "05a92e9e9707276fca3c6b7c52c29e6a97b84537");
const {DegreeReader} = require(file("47-degree-replay.cjs"));
const {verifyPrimeArchive} = require(path.join(forest,"verify-primes.cjs"));
const outer = json(path.join(forest, "optimal-width/outer-certificate.json"));
const originalLucas = json(path.join(forest, "lucas-90.json"), "5a44178eeee8ea48ac03a42dafcd8b22b253673d");
const extra = json(path.join(__dirname, "verification/predecessor-lucas.json"));
const allLucas = new Map(originalLucas.concat(outer.newLucas,extra).map(row=>[row.n,row]));
const {prime} = verifyPrimeArchive([...allLucas.values()]);
const packet = read(file("47-degree-v2.lean"), "55cc2f51e4ea2e0e7de456c96ecf1d8aac56a8b6");
const meta = json(file("47-degree-v2-cursors.json"), "69d229c8f7c0189e87e45cc70ee1249000dfc985");
const reader = new DegreeReader(packet,meta);
function makeAudit(prime) {
  const seed = {level:46,b:43,c:2,D:"16777216",X:[13,19,31,43]};
  const order = (a,b) => a < b ? -1 : a > b ? 1 : 0;
  const count = {edges:0,distinct_successor_primes:0,recovered_from_cache:0,
    max_removed:0,by_removed:{},by_two_exponent:{},by_three_exponent:{},max_successor:"0"};
  const fact = new Map();
  const support = s => s.X.map(BigInt).sort(order);
  function factor(p, parent) {
    if(fact.has(p)) {count.recovered_from_cache++;return fact.get(p);}
    if(!prime(p)) throw Error("Missing deterministic primality certificate at "+p);
    let n=p+1n, k=0, j=0;
    while(n%2n===0n) {n/=2n;k++;}
    while(n%3n===0n) {n/=3n;j++;}
    const removed=[];
    for(const f of parent) if(n%f===0n) {removed.push(f);n/=f;}
    if(n!==1n || k<1 || removed.some(f=>f<=3n||!prime(f))) throw Error("Non-squarefree or incomplete factorization at "+p);
    const entry={k,j,removed};
    fact.set(p,entry);count.distinct_successor_primes++;
    return entry;
  }
  function accept(from,to) {
    const X=support(from),Y=support(to),p=BigInt(to.b);
    const {k,j,removed}=factor(p,X);
    if(!Y.length || Y[Y.length-1]!==p || p<=BigInt(from.b) || Y.some((v,i)=>i>0&&v===Y[i-1])) throw Error("Invalid child maximum/support "+p);
    const previous=Y.slice(0,-1).concat(removed).sort(order);
    if(String(previous)!==String(X) || previous[previous.length-1]!==BigInt(from.b)) throw Error("Wrong predecessor support at "+p);
    if(to.level+1!==from.level || to.c+j!==from.c || BigInt(to.D)!==(BigInt(from.D)<<BigInt(k))) throw Error("Wrong predecessor coordinates at "+p);
    count.edges++;count.max_removed=Math.max(count.max_removed,removed.length);
    count.by_removed[removed.length]=(count.by_removed[removed.length]||0)+1;
    count.by_two_exponent[k]=(count.by_two_exponent[k]||0)+1;
    count.by_three_exponent[j]=(count.by_three_exponent[j]||0)+1;
    if(p>BigInt(count.max_successor))count.max_successor=String(p);
  }
  function child(from,p) {
    const X=support(from),n=BigInt(p);
    let v=n+1n,k=0,j=0;
    while(v%2n===0n){v/=2n;k++;}
    while(v%3n===0n){v/=3n;j++;}
    const left=X.filter(f=>{if(v%f!==0n)return true;v/=f;return false;});
    if(v!==1n||j>from.c)throw Error("Invalid outer successor "+p);
    return {level:from.level-1,b:String(p),c:from.c-j,D:String(BigInt(from.D)<<BigInt(k)),X:left.concat(n).sort(order).map(String)};
  }
  return {accept,child,count,seed};
}

function auditForest(reader, outer, prime, countLimit=Infinity) {
  const audit=makeAudit(prime);
  const root=audit.seed;
  const rootKids=outer.root43certificate[3].map(p=>audit.child(root,p));
  for(const next of rootKids)audit.accept(root,next);
  const stack=rootKids.slice(1).reverse();
  for(const row of outer.afterPrime47) {
    const state=stack.pop();
    if(!state)throw Error("Too many original outer rows");
    const kids=(row?row[3]:[]).map(p=>audit.child(state,p));
    for(const next of kids)audit.accept(state,next);
    for(let i=kids.length-1;i>=0;i--)stack.push(kids[i]);
  }
  if(stack.length)throw Error("Incomplete outer preorder");
  const first=rootKids[0];
  const probedOuter=audit.count.edges;
  const mixedStack=[[first,null]];
  let visited=0,terminal=0;
  while(mixedStack.length&&visited<countLimit) {
    const [state,parent]=mixedStack.pop();
    const data=reader.step(state,parent);visited++;
    if(data.terminal)terminal++;
    const seen=new Set();
    for(const next of data.children){if(seen.has(String(next.b)))throw Error("Repeated sibling");seen.add(String(next.b));audit.accept(state,next);}
    for(let i=data.children.length-1;i>=0;i--)mixedStack.push([data.children[i],data.z]);
  }
  return {source_mixed_nodes:visited,mixed_terminals:terminal,outer_including_root_edges:probedOuter,
    cursor:reader.position(),complete:mixedStack.length===0,...audit.count};
}
const result = auditForest(reader, outer, prime);
if (!result.complete || result.source_mixed_nodes !== 369516 || result.mixed_terminals !== 91148 ||
    String(result.cursor) !== "727682,46351,278368,-1" || result.outer_including_root_edges !== 2953 ||
    result.edges !== 369515+2953) throw Error("Incomplete predecessor audit");
console.log(JSON.stringify(result,null,2));
