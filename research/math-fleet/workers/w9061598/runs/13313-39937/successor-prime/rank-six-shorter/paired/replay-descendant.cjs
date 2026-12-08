"use strict";
const fs=require("node:fs"), path=require("node:path"), assert=require("node:assert/strict");
const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
const prefix="../../fixed-primary-overlap/";
const {smoothCompanion}=require(prefix+"smooth-companion.cjs");
function jacobi(a,n){a=(a%n+n)%n;let sign=1;while(a){while(!(a%2n)){a/=2n;if(n%8n===3n||n%8n===5n)sign=-sign}[a,n]=[n,a];if(a%4n===3n&&n%4n===3n)sign=-sign;a%=n;}return n===1n?sign:0}
function ppow(a,e,n){let x=1n;a=(a%n+n)%n;while(e){if(e%2n)x=x*a%n;a=a*a%n;e/=2n}return x}

function verify(){
 const opts=read(prefix+"complete.json").finalPairOptions.filter(r=>r.kind==="descendant");
 const tips=read("words.json").tips, C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);
 const marks=["10321","13313","39937","1238926361552897","93461639715357977769163558199606896584051237541638188580280321"];
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a;};
 const req=new Set(),pq=new Set(),comps=[new Set(),new Set()],out=[];
 for(const row of opts){
  const j=BigInt(row.j),d=BigInt(row.d),Q=d*(j-1n)-1n;
  for(const[i,b]of [13313,39937].entries()){
   const N=(BigInt(b)**64n+1n)/2n;
   function character(v){
    const k=b+"-"+v+".json",r=read(prefix+"traces/"+k);
    assert.equal(r.base,b);assert.equal(r.discriminant,v);assert.equal(r.exponentBits,92722);
    assert.equal(gcd(BigInt(r.residue)-2n,N),1n);assert.equal(r.gcd,"1");req.add(k);
   }
   function period(v){
    const k=b+"-"+v+".json",r=read(prefix+"periods/"+k);
    assert.equal(r.base,b);assert.equal(r.ell,v);assert.equal(r.gcd,"1");
    assert.equal(r.nonzeroRootGcd,"1");assert.equal(r.denominatorGcd,"1");assert.equal(r.exponentBits,92722);pq.add(k);
   }
   function eligible(v){
    const t=BigInt(v);
    if(jacobi(t,N)!==(t%4n===1n?1:-1)){character(v);return false;}
    if(t%4n===1n && ppow(-N,(t-1n)/4n,t)!==1n){character(v);period(v);return false;}
    return true;
   }
   assert.ok(!marks.some(eligible));const allowed=tips.filter(eligible);
   let ds=[1n];for(const v of allowed)ds.push(...ds.map(x=>x*BigInt(v)));
   const D=ds.filter(x=>Q*x%1024n===1n&&[1n,3n,9n].includes((2n*Q*x-1n)%13n));
   let hs=[];
   if(D.length){
    hs=[1n];for(const v of tips){if(BigInt(v)%4n===3n){character(v);continue;}hs.push(...hs.map(y=>y*BigInt(v)));}
    for(const y of hs)comps[i].add(String(y));
   }
   out.push({j:row.j,d:row.d,b,QatR1:String(Q),eligible:allowed,
    admissibleD:D.map(x=>({D:String(x),gcd:String(gcd(C,N-2n*(d+1n)*x-1n))})),
    hProducts:hs.map(String),common:String(gcd(C,N-1n))});
  }
 }
 const products=comps.map(s=>[...s]),core={out,need:[],quadratics:[...req],quartics:[...pq],products};
 assert.deepEqual(core,read("descendant-fixed.json"));
 const smooth=products.map((xs,i)=>smoothCompanion([13313,39937][i],xs));
 assert.deepEqual(smooth,read("descendant-companions.json"));
 for(const r of out){assert.equal(r.common,"1");for(const d of r.admissibleD)assert.equal(d.gcd,"1");}
 assert.ok(smooth.every(x=>x.hits.length===0));console.log(out.length,"assignments",req.size,"quadratic certificates",pq.size,"quartic certificates",smooth.map(z=>z.exactDivisions),"divisions");
}
verify();
