"use strict";
const fs=require("node:fs"), path=require("node:path"), crypto=require("node:crypto");
const {verify,verifyCurveChain}=require("./verify-competing-curves.js");
const pock=require("../../../six-spoke-shearer/reconstructed-inputs/nine-pocklington.js");
const order=require("./cube-root-primality.js");

function replayShell(root, groups, primes, full) {
  const m=BigInt(root.m), a=BigInt(root.a), k=BigInt(root.k), w=BigInt(root.w), square=m*m;
  let v=1n, b=w%m;
  for(let e=(m-1n)/2n;e;e>>=1n,b=b*b%m)if(e&1n)v=v*b%m;
  if(!(k>0n && k<(1n<<a) && k%2n===1n && m===k*(1n<<a)+1n && v===m-1n))throw Error("Proth root");
  if(new Set(groups.map(g=>g.p)).size!==groups.length)throw Error("duplicate residual");
  const top=groups.reduce((x,g)=>{const D=BigInt(g.D);return D>x?D:x;},0n)+2n*m;
  const f=[0n,1n];
  while(f.at(-1)<=top) f.push(f.at(-2)+f.at(-1));
  const shifts=new Map(), domain=new Map();
  let pairCount=0;
  for(let j=2;f[j]*f[j]+1n<=top;j++){
    for(let i=2;i<f.length;i++){
      const u=f[i]+f[j]*f[j];if(u>top)break;
      if(!((f[i]|f[j])&1n))continue;
      if(!shifts.has(u))shifts.set(u,[i,j]);
      if(u<=2n*m){pairCount++;if(!domain.has(u))domain.set(u,[i,j]);}
    }
  }
  const free=new Set(domain.keys()),witnesses=[];
  for(const [idx,g] of groups.entries()){
    if(!primes.has(g.p))continue;
    const p=BigInt(g.p),D=BigInt(g.D);
    if(p!==square-D || p<3n || p===square || !(p&1n))throw Error("prime residual mismatch");
    let hits=0;
    for(const u of free){
      const to=shifts.get(u+D);
      if(!to)continue;
      const [i,j]=domain.get(u),[s,t]=to,n=square+u;
      if(!(n>450n&&n<(m+1n)**2n&&f[i]+f[j]**2n===u&&
         p+f[s]+f[t]**2n===n&&((f[s]|f[t])&1n)&&((f[i]|f[j])&1n)))throw Error("H2 row");
      free.delete(u);hits++;witnesses.push([String(u),i,j,s,t,idx]);
    }
    if(full && hits!==g.count)throw Error("greedy count mismatch at "+idx);
  }
  if(full&&(free.size||primes.size!==groups.length))throw Error("incomplete H2 shell");
  witnesses.sort((a,b)=>BigInt(a[0])<BigInt(b[0])?-1:1);
  return {prime_root:String(m),full_shell:full,max_offset:String(2n*m),eligible_index_pairs:pairCount,
    eligible_distinct_inputs:domain.size,proven_distinct_inputs:witnesses.length,remaining:free.size,
    certified_primes:primes.size,group_count:groups.length,witnesses};
}

function main(){
  const read=p=>JSON.parse(fs.readFileSync(path.join(__dirname,p),"utf8"));
  const files=folder=>fs.readdirSync(path.join(__dirname,folder)).filter(n=>n.endsWith(".json")).sort().map(n=>folder+"/"+n);
  const plan=read("complete-prime-square-B16-candidates.json"),base=plan.root,primes=new Set();
  let links=0,operations=0,orderNodes=0;
  function record(c){if(primes.has(c.root))throw Error("duplicate prime certificate");primes.add(c.root);
    links+=c.elliptic_links;operations+=c.affine_additions+c.affine_doublings;}
  for(const row of read("certified-far-competitors-B16.json"))record(verify(row,base));
  for(const file of files("whole-shell-B16-order-certificates")){
    const cert=read(file).pocklington;orderNodes+=order.verifyPocklington(cert);
    for(const n of cert.done){if(primes.has(n))throw Error("duplicate order certificate");primes.add(n);}
  }
  for(const file of files("complete-shell-B16-independent")){
    for(const rec of read(file)){
      const g=plan.groups[rec.index],c=rec.certificate;
      if(!g||g.p!==rec.p||g.D!==rec.D||g.count!==rec.candidate_group_size)throw Error("certificate index");
      const a=verifyCurveChain(c.links,c.leaf,c.pocklington,pock);
      if(a.root!==g.p||JSON.stringify(a)!==JSON.stringify(rec.audit))throw Error("curve audit");
      record(a);
    }
  }
  const full=!process.argv.includes("--partial");
  const result=replayShell(base,plan.groups,primes,full);
  if(result.eligible_distinct_inputs!==16349 || (full && result.certified_primes!==650))throw Error("wrong shell");
  const digest=crypto.createHash("sha256");
  for(const w of result.witnesses)digest.update(w.join(",")+"\n");
  delete result.witnesses;
  console.log(JSON.stringify({...result,elliptic_links:links,affine_steps:operations,
     pure_order_nodes:orderNodes,ordered_row_sha256:digest.digest("hex")},null,2));
}
if(require.main===module)main();
module.exports={replayShell};
