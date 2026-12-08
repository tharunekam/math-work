"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
function primarySizeTest(opt){
 const j=BigInt(opt.j),d=BigInt(opt.d),D=j*d,r=13313n+39936n*BigInt(opt.firstK),Q=D*r-d-1n,c=d*(j-1n)-1n;
 if(j%4n!==0n)return {status:"first-exceptional"};
 if(c%4n===3n)return {status:"two-ordinary",powers:[]};
 if(c%16n===1n)return {status:"order-at-least-sixteen"};
 let e=0,u=c-1n;while((u&1n)===0n){u>>=1n;e++;}
 const powers=[];
 for(let k=1;k<e;k++){const h=1n<<BigInt(k),N=(d+1n)**h+D**h;powers.push({k,n:String(N),belowLeastQ:N<Q});}
 return {status:powers.every(x=>x.belowLeastQ)?"r-orders-cleared-by-size":"possible-small-r-order",powers};
}
function affineQuotients(opt,test){
 const j=BigInt(opt.j),d=BigInt(opt.d),A=j*d,C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),P=39936n*A,Q0=13313n*A-d-1n,lo=BigInt(opt.firstK),hi=BigInt(opt.lastK),Qmin=Q0+P*lo,Qmax=Q0+P*hi;
 const mod=(x,p)=>(x%p+p)%p;let a=Q0,b=P,u=1n,v=0n;while(b){const q=a/b;[a,b]=[b,a-q*b];[u,v]=[v,u-q*v];}
 const result={properCommon:String(a),powers:[],divisors:[]};
 if(a!==1n){if(a>=Qmin)throw Error("common factor is not proper");return result;}
 const inv=mod(u,P);for(const entry of test.powers){const N=BigInt(entry.n),minT=(N+Qmax-1n)/Qmax,maxT=N/Qmin,raw=mod(N*inv,P),first=minT+mod(raw-minT,P);let divisions=0,integerQ=0,firstHit=null;for(let t=first;t<=maxT;t+=P){divisions++;if(t<=0n||N%t)continue;const Q=N/t;if(Q<Qmin||Q>Qmax||(Q-Q0)%P!==0n)throw Error("bad invariant");const k=(Q-Q0)/P,r=13313n+39936n*k;integerQ++;if(C%r===0n){firstHit=String(k);result.divisors.push(String(k));}}
 result.powers.push({k:entry.k,minT:String(minT),maxT:String(maxT),modulus:String(P),residue:String(raw),divisions,integerQ,firstHit});}return result;
}
const dir=__dirname,pair=path.resolve(dir,".."),read=(d,n)=>JSON.parse(fs.readFileSync(path.join(d,n),"utf8")),all=(d,re)=>fs.readdirSync(d).filter(n=>re.test(n)).sort().flatMap(n=>read(d,n)),profiles=all(pair,/^profiles-\d+\.json$/),expected=all(dir,/^affine-quotient-\d+\.json$/),rows=[];
for(const [i,z] of profiles.entries())for(const [k,o] of z.options.filter(x=>x.kind==="descendant").entries()){const v=primarySizeTest(o);if(v.status==="possible-small-r-order")rows.push({i,k,...affineQuotients(o,v)});}
assert.deepEqual(rows,expected);assert.equal(rows.length,630);assert(rows.every(x=>x.properCommon==="1"&&!x.divisors.length&&x.powers.every(y=>y.divisions===0)));console.log("All 630 affine order-4/8 candidates are outside the exact coquotient class");