"use strict";
// Exact, independent replay of the path-ratio theorem on the W114 reference 47
// tree and W406's least-support remaining arms of the registered finite-43 root.
function auditRatios(reader, outer, required, observeEdge) {
  const root={level:46,b:43,c:2,D:"16777216",X:[13,19,31,43]};
  const primeSet=new Set(required.map(String));
  const distinct=new Set(), ratioByState=new WeakMap(), byDepth=[];
  const summary={states:0,terminal:0,nonterminal:0,maxDepth:0,numeratorBits:0,denominatorBits:0};
  function gcd(a,b) {while(b){const r=a%b;a=b;b=r;}return a;}
  function inspect(s,n,d) {
    const B=6n*3n**BigInt(s.c)*s.X.reduce((k,p)=>k*BigInt(p),1n),D=BigInt(s.D);
    if(n*B!==d*D||D!==2n*n||B!==2n*d||gcd(n,d)!==1n)throw Error("Wrong reduced path ratio");
    const key=n+"/"+d;
    if(distinct.has(key))throw Error("Duplicate reduced ratio across distinct tree occurrences");
    distinct.add(key);ratioByState.set(s,[n,d]);
    const dep=46-s.level;
    const terminal=n>=d;
    if(dep<0||(D>=B)!==terminal)throw Error("Wrong terminal classification");
    summary.states++;summary[terminal?"terminal":"nonterminal"]++;
    summary.maxDepth=Math.max(summary.maxDepth,dep);
    summary.numeratorBits=Math.max(summary.numeratorBits,n.toString(2).length);
    summary.denominatorBits=Math.max(summary.denominatorBits,d.toString(2).length);
    byDepth[dep]??={nonterminal:0,terminal:0};
    byDepth[dep][terminal?"terminal":"nonterminal"]++;
    return terminal;
  }
  function edge(s,t) {
    if (observeEdge) observeEdge(s,t);
    const [n,d]=ratioByState.get(s),p=BigInt(t.b);
    if(p<=BigInt(s.b)||p%2n!==1n||!primeSet.has(String(p)))throw Error("Invalid successor prime");
    const raw=n*(p+1n), den=d*p, g=gcd(raw,den);
    inspect(t,raw/g,den/g);
  }
  function child(s,p) {
    const q=BigInt(p);let a=q+1n,k=0,j=0;
    while(a%2n===0n){a/=2n;k++;}
    while(a%3n===0n){a/=3n;j++;}
    const left=s.X.map(BigInt).filter(x=>{if(a%x)return true;a/=x;return false;});
    if(a!==1n||j>s.c)throw Error("Invalid outer factorization");
    return {level:s.level-1,b:String(p),c:s.c-j,D:String(BigInt(s.D)<<BigInt(k)),X:left.concat(q).map(String)};
  }
  inspect(root,8388608n,8889777n);
  const rootKids=outer.root43certificate[3].map(p=>child(root,p));
  rootKids.forEach(t=>edge(root,t));
  const stack=rootKids.slice(1).reverse();
  for(const row of outer.afterPrime47){
    const s=stack.pop();if(!s)throw Error("Too many outer rows");
    const ts=(row?row[3]:[]).map(p=>child(s,p));
    ts.forEach(t=>edge(s,t));
    for(let j=ts.length-1;j>=0;j--)stack.push(ts[j]);
  }
  if(stack.length)throw Error("Incomplete outer rows");
  const mixed=[[rootKids[0],null]];
  let full47=0,terminal47=0;
  while(mixed.length){
    const [s,prior]=mixed.pop(), w=reader.step(s,prior);
    const [n,d]=ratioByState.get(s);
    if((n>=d)!==(w.terminal===true))throw Error("Original decoder disagrees on terminality");
    full47++;if(w.terminal)terminal47++;
    w.children.forEach(t=>edge(s,t));
    for(let j=w.children.length-1;j>=0;j--)mixed.push([w.children[j],w.z]);
  }
  const cursor=reader.position();
  if(full47!==369516||terminal47!==91148||summary.states!==372469||String(cursor)!=="727682,46351,278368,-1")throw Error("Reference forest incomplete");
  return {registeredRoot:{n:8388608,d:8889777},...summary,distinctReducedRatios:distinct.size,
    branch47States:full47,branch47Terminals:terminal47,finalCursor:cursor,byDepth};
}
module.exports={auditRatios};
if(require.main===module){
  const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
  const w=path.resolve(__dirname,"../../../../.."), numerical=path.join(w,"w114/runs/20261205-erdos1052-43-certificate/numerical");
  const read=(p,h)=>{const raw=fs.readFileSync(p);const sha=crypto.createHash("sha1").update("blob "+raw.length+"\0").update(raw).digest("hex");
    if(sha!==h)throw Error("Unpinned input "+p);return raw.toString("utf8");};
  const json=(p,h)=>JSON.parse(read(p,h));
  const decoder=path.join(numerical,"47-degree-replay.cjs");
  read(decoder,"901a5273ac2c776c8e0540cbc5f5921e53c18df6");
  read(path.join(numerical,"high_horizon.cjs"),"3c539a1ed30c7160924bae83f4bbadab5a916f3f");
  const reader=new (require(decoder).DegreeReader)(read(path.join(numerical,"47-degree-v2.lean"),"55cc2f51e4ea2e0e7de456c96ecf1d8aac56a8b6"),json(path.join(numerical,"47-degree-v2-cursors.json"),"69d229c8f7c0189e87e45cc70ee1249000dfc985"));
  const outer=JSON.parse(fs.readFileSync(path.resolve(__dirname,"../outer-certificate.json"),"utf8"));
  const required=json(path.join(__dirname,"forest-primes/targets.json"),"a749827ca080ddeaa8fffe6f6c8ec355551750d2");
  const fast = process.argv.includes('--fast') ? require('./audit_fast.cjs').makeFastAudit() : undefined;
  const result = auditRatios(reader,outer,required,fast?.visit);
  if (fast) result.fast = fast.finish();
  console.log(JSON.stringify(result,null,2));
}
