"use strict";
const fs=require("node:fs"),path=require("node:path");
const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
function invert(t,C){let a=C,b=(t%C+C)%C,u=0n,v=1n;while(b){const q=a/b;[a,b]=[b,a%b];[u,v]=[v,u-q*v];}if(a!==1n)throw Error("non-unit Lucas denominator");return (u%C+C)%C;}
function scalar(t,e,n){let x=2n,y=t;for(const bit of e.toString(2)){const xy=(x*y-t)%n;if(bit==="0"){x=(x*x-2n)%n;y=xy;}else{x=xy;y=(y*y-2n)%n;}}return (x+n)%n;}
function quadratic(t,e,n){let a=0n,b=1n;for(const bit of e.toString(2)){const aa=a*a%n,ab=a*b%n,bb=b*b%n,c=(t*aa+2n*ab)%n,d=(bb-aa)%n;if(bit==="1"){a=(t*c+d)%n;b=-c;}else{a=c;b=d;}}return ((t*a+2n*b)%n+n)%n;}
function exponent(C,pool,six){const marks=[2n,13313n,39937n,1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n];if(six)marks.push(10321n);let E=C**63n*pool.reduce((w,p)=>w*BigInt(p),1n);for(const b of marks){let x=1n;while(x*b<=C+1n)x*=b;E*=x;}return E;}
function run(C,d,power,old,kind){
 const q=BigInt(d);if(q%4n!==3n)throw Error("wrong character");
 const trace=2n*(4n+q)*invert(4n-q,C)%C;
 if(old&&(old.gcd!=="1"||BigInt(old.trace)!==trace||gcd(BigInt(old.residue)-2n,C)!==1n))throw Error("incorrect original record");
 const t=old?BigInt(old.residue):trace,a=scalar(t,power,C),b=quadratic(t,power,C);
 if(a!==b)throw Error("independent Lucas methods disagree");
 return {prime:String(d),source:kind||"fresh",evaluatedExponentBits:power.toString(2).length,trace:String(trace),residue:String(a),gcd:String(gcd(C,a-2n))};
}
function context(){
 const plan=read("trace-plan.json"),C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),base=read("../rank-five-2p50.json").poolCertificate.union.map(String);
 const extra=read("../rank-five-21-spare/plan.json").certifiedPoolAdditions.map(String),six=read("../rank-six-spare35-geometry.json").pool.map(String);
 const named=read("../rank-six-spare35-geometry.json").newDiscriminants;
 const sources={"five-328":{e:exponent(C,base,false),rows:read("../rank-five-final-tip-obstructions.json").rows},
   "five-338":{e:exponent(C,[...base,...extra],false),rows:[0,1,2,3].flatMap(i=>read("../rank-five-21-spare/trace-"+i+".json"))},
   "six-387":{e:exponent(C,six,true),rows:[...read("../rank-six-spare35-traces/composed.json").rows,...named.map(q=>read("../rank-six-spare35-traces/fresh-"+q+".json"))]}};
 const E=exponent(C,plan.pool,true);if(String(C)!==plan.C||E.toString(2).length!==plan.fullExponentBits)throw Error("wrong common exponent");
 for(const [k,v] of Object.entries(sources)){if(E%v.e||v.e.toString(2).length!==plan.recipes[k].baseBits||(E/v.e).toString(2).length!==plan.recipes[k].ratioBits)throw Error("invalid composition for "+k);}
 return {C,plan,check:d=>{const k=plan.sources[d],s=sources[k],old=k?s.rows.find(x=>String(x.prime)===String(d)):null;if(k&&!old)throw Error("missing source");return run(C,d,k?E/s.e:E,old,k);}};
}
module.exports={run,context};
if(require.main===module){const r=context(),d=process.argv[2];if(!r.plan.discriminants.includes(d))throw Error("unknown discriminant");console.log(JSON.stringify(r.check(d)));}
