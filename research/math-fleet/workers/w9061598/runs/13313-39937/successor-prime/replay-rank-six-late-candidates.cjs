"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const {makeWideTail,lowerForPrefix}=require("./wide-fixed-rank-tail.cjs");
const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
const late=read("rank-six-late-candidates.json"),earlier=read("rank-six-34-low.json"),oldTips=read("rank-six-33-tip-obstructions.json");
const mode=process.argv[2]||"all";
function quadraticTrace(t, e, modulus){
 let a=0n, b=1n;
 for(const bit of e.toString(2)){
   const aa=(a*a)%modulus, ab=(a*b)%modulus, bb=(b*b)%modulus;
   const c=(t*aa+2n*ab)%modulus,d=(bb-aa)%modulus;
   if(bit==="1"){a=(t*c+d)%modulus;b=-c}else{a=c;b=d}
 }
 return ((t*a+2n*b)%modulus+modulus)%modulus
}

function tracePair(t,e,n) {
  let x=2n,y=t;
  for (const bit of e.toString(2)) {
    const xy=(x*y-t)%n;
    if (bit==="0") { x=(x*x-2n)%n; y=xy; }
    else { x=xy; y=(y*y-2n)%n; }
  }
  return (x+n)%n;
}


function cTipProfile(tips,pool,trace){
 const N=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);
 const known=[2n,10321n,13313n,39937n,1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n];
 let E=N**63n*pool.reduce((x,v)=>x*BigInt(v),1n);
 for(const b of known){
   let power=1n;while(power*b<=N+1n)power*=b;E*=power;
 }
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
 const inverse=(a)=>{let u=0n,v=1n,x=N,y=(a%N+N)%N;while(y){const q=x/y;[x,y]=[y,x-q*y];[u,v]=[v,u-q*v]}if(x!==1n)throw Error("denominator has divisor "+x);return (u%N+N)%N};
 const rows=tips.map(p=>{const d=BigInt(p);if(d%4n!==3n)throw Error("wrong sign");const t=2n*(d+4n)*inverse(4n-d)%N;
  const z=trace(t,E,N),g=gcd(N,z-2n);return {prime:p,trace:String(t),residue:String(z),gcd:String(g)}});
 return {exponentBits:E.toString(2).length,rows}
}
function exactFloorRoot(n,e) {
 const k=BigInt(e),bits=n.toString(2).length,t=Math.max(bits-51,0);
 const log=(Math.log2(Number(n>>BigInt(t)))+t)/e,shift=Math.floor(log)-47;
 let x=BigInt(Math.ceil(2**(log-shift)*(1+1e-11)));
 if(shift>=0)x<<=BigInt(shift);else x>>=BigInt(-shift);
 if(x<1n)x=1n;
 while(x**k<n)x+=(x>>40n)+1n;
 while(true){const z=((k-1n)*x+n/(x**(k-1n)))/k;if(z>=x)break;x=z}
 if(x**k>n||(x+1n)**k<=n)throw Error("incorrect root bounds");
 return x
}
function checkTipSatellite(tip,limit=null) {
 const t=BigInt(tip),r0=1n<<48n;
 const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);
 const F=1238926361552897n,P=93461639715357977769163558199606896584051237541638188580280321n;
 const cap=(C/r0+1n)/2n; const hits=[];let Hcount=0,direct=0,roots=0,congruentRoots=0;
 for(let x=t;x<=cap;x*=10321n)for(let u=x;u<=cap;u*=P)for(let v=u;v<=cap;v*=F){
  if(v%6656n!==1n)continue;
  for(let w=v;w<=cap;w*=39937n)for(let H=w;H<=cap;H*=13313n) {
   if(limit!==null && Hcount>=limit)return {Hcount,direct,roots,congruentRoots,hits};
   Hcount++;
   const hmod=H%3n;
   if(hmod===1n && H>1n){direct++;const s=2n*H-1n;if(C%s===0n)hits.push({case:"direct",s:String(s),H:String(H)})}
   const val=C/(2n*H),max=Math.floor((val.toString(2).length-1)/48);
   // r-1>=2^48, hence val >= (2^48)^e.  a is odd, and H*r^b=1 (mod 3).
   for(let e=hmod===1n?3:2;e<=max;e+=2){
    const r=exactFloorRoot(val,e)+1n;roots++;
    if(r%39936n!==13313n || r<=r0)continue;
    congruentRoots++;
    if(C%r===0n)hits.push({case:"root",r:String(r),H:String(H),e});
   }
  }
 }
 return {tip:String(t),Hcount,direct,roots,congruentRoots,hits};
}
function exactTipMax(row,rank){
 const bases=[1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n,...(rank===6?[10321n]:[])],M=1n<<64n;
 const tries=bases.map(b=>{let x=b%(4n*M),seen=new Set(),tree={};while(!seen.has(x)){seen.add(x);let bits=(M-(x+3n)/4n)%M,node=tree;for(let i=0;i<64;i++){const bit=Number(bits&1n);node[bit]??={};node=node[bit];bits>>=1n}x=x*x%(4n*M)}if(x!==1n)throw Error("orbit");return tree});
 let tips=[31n,223n,607n];for(const v of row){const q=BigInt(v);tips=[...tips.filter(p=>(q+1n)%p!==0n),q]}
 const products=[1n];for(const p of tips){const len=products.length,B=BigInt(p);for(let i=0;i<len;i++)products.push(products[i]*B%M)}
 const maxima=tries.map(tree=>{let high=0;for(const d of products){
   let node=tree,a=Number(d&0xffffffffn)>>>0,b=Number(d>>32n)>>>0,k=0;
   while(k<64){const next=node[(k<32?a:b)&1];if(!next)break;node=next;if(k<32)a>>>=1;else b>>>=1;k++}
   if(k===64)throw Error("modulus too small");if(k>high)high=k;
  }return high});
 const val=q=>{let x=BigInt(q)+1n,k=0;while(x%2n===0n){x/=2n;k++}return k};
 const low=[3,5,7,19,31,223,607,...row].reduce((a,b)=>a+val(b),0),sum=low+6+8+438+490+maxima.reduce((a,b)=>a+b,0);
 return {low,moments:maxima,sum,addC:sum+1523,addCandB:sum+1523+490,addCandA:sum+1523+438}
}
if(mode==="all"||mode==="forest"){
 const model=makeWideTail({rank:6,minRRoot:2**52}),first=(1n<<50n)-1n,cutoff=(1n<<54n)-1n;
 const extended=[],union=new Set(earlier.poolCertificate.pool.map(String));
 for(const [index,row] of earlier.boundary32.entries()){
   const lower=lowerForPrefix(row,6),upper=model.bound(row,cutoff).upper,next=[];assert.ok(upper<lower);
   for(const q of model.candidates(row,first,cutoff-1n)){
     if(model.bound(row,q).upper<lower)break;
     next.push(String(q));union.add(String(q));extended.push([...row.map(String),String(q)]);
   }
   assert.deepEqual({index,candidates:next,lower:String(lower),upperAtCut:String(upper)},late.boundaries[index]);
 }
 assert.deepEqual([...union].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1),late.pool);
 assert.deepEqual(extended,late.shapes.map(x=>x.row));
 const group=new Set([1]);
 for(const b of [13313n,39937n,10321n,1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n]){
   const u=Number(b%6656n);for(const x of [...group]){let y=x;do{group.add(y);y=y*u%6656}while(y!==x)}
 }
 const discr=new Set(),products=new Set();
 for(const [i,row] of extended.entries()){
  let tips=[31n,223n,607n];for(const v of row){const q=BigInt(v);tips=[...tips.filter(p=>(q+1n)%p!==0n),q]}
  for(const p of tips)if(p%4n===3n)discr.add(String(p));
  let choices=[1n];for(const p of tips)if(p%4n===1n)choices.push(...choices.map(x=>x*p));
  const allowed=choices.filter(x=>[...group].some(y=>y*Number(x%6656n)%6656===1)).map(String);
  allowed.forEach(x=>products.add(x));
  assert.deepEqual({row,tips:tips.map(String),allowed},late.shapes[i]);
  assert.deepEqual(exactTipMax(row,6),late.partialWeights[i]);
 }
 assert.deepEqual([...discr],late.discriminants);assert.deepEqual([...products],late.products);
 assert.equal(Math.max(...late.partialWeights.map(x=>x.addC)),late.largestTotal);
 const D=late.pool.map(BigInt).reduce((x,y)=>x*y,1n),bits=D.toString(2).length,powers=late.added.map(BigInt).reduce((x,y)=>x*y,1n)**51n;
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
 assert.equal(bits,late.combinedBits);assert.equal(powers.toString(2).length,late.extraFixedExponentBits);
 for(const [i,row] of earlier.poolCertificate.rows.entries()){
   const n=(BigInt(row.base)**64n+1n)/2n,z=tracePair(BigInt(row.residue),powers,n);
   assert.equal(z,quadraticTrace(BigInt(row.residue),powers,n));assert.equal(gcd(D,n),1n);
   assert.deepEqual({base:row.base,gcd:String(gcd(n,z-2n)),residue:String(z)},late.fixed[i]);
 }
 const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);assert.equal(String(gcd(D,C)),late.gcdC);
 for(const [i,row] of late.variable.entries()){
  const b=BigInt(row.base);let x=b%D;
  for(let j=0;j<bits;j++)x=x*x%D;
  assert.equal(String(gcd(D,x-1n)),row.terminal);
  const small=[];for(let j=[3,9,9][i];;j++){const K=(b**(2n**BigInt(j))+3n)/4n;if(K>D){small.push({j,larger:true});break}const h=gcd(D,K);small.push({j,gcd:String(h),cofactorBits:(K/h).toString(2).length})}
  assert.deepEqual(small,row.small);
 }
 console.log(extended.length+" 33-prime candidates,",late.pool.length+" pool elements, binary bound",late.largestTotal);
}
if(mode==="all"||mode==="traces"){
 for(const method of [tracePair,quadraticTrace]){
  const calc=cTipProfile(late.discriminants,late.pool,method);assert.deepEqual(calc.rows,late.traceRows);
  assert.ok(calc.rows.every(x=>x.gcd==="1"));console.log(method.name,calc.rows.length,"unit gcds");
 }
}
if(mode==="all"||mode==="roots"){
 const previous=new Map(oldTips.rootChecks.map(r=>[r.tip,r])),extra=new Map(late.supplementaryRootCases.map(r=>[r.tip,r]));
 for(const tip of late.products){const data=extra.get(tip)||previous.get(tip);assert.ok(data);assert.deepEqual(checkTipSatellite(tip),data);assert.equal(data.hits.length,0)}
 console.log("All ten C-cofactor support products excluded.");
}
