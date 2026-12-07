"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict"),crypto=require("node:crypto");
function computeNamed36(source,previous) {
const base=source.slice(0,source.indexOf("function run()")),modelOf=code=>Function(code+"\nreturn makeModel")();
const seed=Function(base+"\nreturn (()=>{const roots=initialMasks.map(mask=>initialPrimes.filter((q,i)=>(mask&2**i)!==0));const model=makeModel({cutoff:2**45,pathThreshold:1e11,degree:2});const a=model.prefixes(roots,33554433,2**33-1);return model.prefixes(a.kept,2**33-1,2**40-1).kept})()")();
let src=base;for(const [a,b]of [["10n**15n","10n**26n"],["const unknownFloor = 2**43","const unknownFloor = 2**51"],["10321n**4n","10321n**6n"],["const stats={nodes:0,full:0,over:0,deficiency:0};","const stats={nodes:0,full:0,over:0,deficiency:0};const complete=old.filter(r=>r.length>=goal).map(r=>r.slice(0,goal));"],["if(a<0n) throw Error(\"unresolved correction\");","if(a<0n) { survivors.push(xs); continue; }"],["if(xs.length+1>=goal) stats.full++;","if(xs.length+1>=goal){stats.full++;complete.push([...xs,q]);}"],["return {stats,survivors,added:","return {stats,survivors,complete,added:"]]){if(src.split(a).length!==2)throw Error("code version");src=src.replace(a,b)}
const m=modelOf(src)({cutoff:2**53,pathThreshold:1e14,degree:3,singleton:true}),r=m.boundedExtension(seed,36,2**50-1),nu=p=>{let v=0,x=BigInt(p)+1n;while(x%2n===0n){x/=2n;v++}return v};let joint=0,arg=null;for(const row of r.complete){const ps=[3,5,7,19,31,223,607,...row],z=ps.reduce((x,q)=>x*BigInt(q),1n).toString(2).length+ps.reduce((x,q)=>x+nu(q),0);if(z>joint){joint=z;arg=row}}const counts={};for(const row of r.survivors)counts[row.length]=(counts[row.length]||0)+1;
const pool=[...new Set([...previous.pool,...seed.flat(),...r.added,3,5,7,19,31,223,607])].sort((a,b)=>a-b),extra=pool.filter(x=>!previous.pool.includes(x)),D=pool.reduce((a,q)=>a*BigInt(q),1n),E=extra.reduce((a,q)=>a*BigInt(q),1n)**51n,C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};const fixed=[];
for(const old of previous.rows){const n=(BigInt(old.base)**64n+1n)/2n,t=BigInt(old.residue);let a=2n,b=t,u=0n,v=1n;for(const bit of E.toString(2)){const y=(a*b-t)%n;if(bit==="0"){a=(a*a-2n)%n;b=y}else{a=y;b=(b*b-2n)%n}const uu=u*u%n,uv=u*v%n,vv=v*v%n,cc=(t*uu+2n*uv)%n,dd=(vv-uu)%n;if(bit==="1"){u=(t*cc+dd)%n;v=-cc}else{u=cc;v=dd}}const z=(a+n)%n;let zz=((t*u+2n*v)%n+n)%n;if(zz!==z||gcd(z-2n,n)!==1n||gcd(n,D)!==1n)throw Error("fixed "+old.base);fixed.push({base:old.base,residue:String(z),gcd:"1"})}
const bits=D.toString(2).length,variable=[];for(const [i,old] of previous.variable.entries()){const b=BigInt(old.t);let z=b%D;for(let j=0;j<bits;j++)z=z*z%D;const small=[];for(let s=[3,9,9][i];;s++){const k=(b**(2n**BigInt(s))+3n)/4n;if(k>D){small.push({s,larger:true});break}const h=gcd(D,k);if(h===k)throw Error("variable");small.push({s,remainingBits:(k/h).toString(2).length,gcd:String(h)})}variable.push({t:old.t,terminal:String(gcd(D,z-1n)),small})}if(gcd(C,D)!==1n)throw Error("seed");const data={input:seed.length,stats:r.stats,completed:r.complete.length,combined:joint,attaining:arg,valuationCap:joint+6+8-1+22+26+23+424+474,minimumExponent:3328,boundaries:counts,smallestGap:r.smallestGap,pool:{pool,extra,gcdC:"1",gcdA:"1",gcdB:"1",bits,exponentBits:E.toString(2).length,fixed,variable}};return {data,rows:r.survivors}
}
function run(){
 const read=f=>fs.readFileSync(path.join(__dirname,f),"utf8"),expected=JSON.parse(read("rank-six-named36.json"));
 const {data,rows}=computeNamed36(read("../global/rank-six-singleton-tail.js"),JSON.parse(read("rank-six-34-low.json")).poolCertificate);
 for(const k of ["input","stats","completed","combined","valuationCap","minimumExponent","boundaries","smallestGap"])assert.deepEqual(data[k],expected[k]);
 assert.ok(data.valuationCap<data.minimumExponent);assert.equal(data.pool.pool.length,expected.poolSize);
 assert.deepEqual(data.pool.extra,expected.extra);assert.equal(data.pool.bits,expected.bits);assert.equal(data.pool.exponentBits,expected.extraExponentBits);
 assert.deepEqual(data.pool.variable.map(v=>v.terminal),expected.variableTerminal);
 for(const [i,hash] of Object.entries(expected.boundarySha256))assert.equal(crypto.createHash("sha256").update(JSON.stringify(rows.filter(a=>a.length===Number(i)))).digest("hex"),hash);
 console.log(JSON.stringify(data,null,2));
}
module.exports={computeNamed36};
if(require.main===module)run();
