"use strict";
// PARI's certificate is an integer or a list of [n,t,s,a,[x,y]].
// Convert all integers to BigInt before this verifier sees them.
function verifyEcpp(expected,certificate,leafPrime) {
  const need=(b,msg)=>{if(!b)throw Error(msg);};
  function mod(a,n){let v=a%n;return v<0n?v+n:v;}
  function gcd(a,b){if(a<0n)a=-a;while(b){const v=a%b;a=b;b=v;}return a;}
  function inv(a,n){
    let old=n,r=mod(a,n),u=0n,v=1n;
    while(r){const q=old/r;[old,r]=[r,old-q*r];[u,v]=[v,u-q*v];}
    need(old===1n,"noninvertible curve denominator");
    return mod(u,n);
  }
  function ellipticStep(row){
    const [n,t,s,rawA,P]=row;
    need(n>3n&&gcd(n,6n)===1n&&s>=1n,"invalid curve header");
    const m=n+1n-t;need(m>0n&&m%s===0n,"invalid curve order");
    const q=m/s;need(q>=2n&&q<n,"invalid descendant");
    // q > (n^(1/4)+1)^2 iff (sqrt(q)-1)^4>n.
    const bnd=q*q+6n*q+1n-n;
    need(bnd>0n&&bnd*bnd>16n*q*(q+1n)**2n,"insufficient Hasse bound");
    const a=mod(rawA,n),x=mod(P[0],n),y=mod(P[1],n);
    const b=mod(y*y-x*x*x-a*x,n);
    need(gcd(mod(4n*a**3n+27n*b*b,n),n)===1n,"singular reduction");
    function add(P,Q){
      if(P===null)return Q;if(Q===null)return P;
      const [x,y]=P,[z,w]=Q;
      if(x===z&&mod(y+w,n)===0n)return null;
      let slope;
      if(x===z){need(y===w,"incompatible curve branches");slope=mod((3n*x*x+a)*inv(2n*y,n),n);}
      else slope=mod((w-y)*inv(z-x,n),n);
      const X=mod(slope*slope-x-z,n);
      return [X,mod(slope*(x-X)-y,n)];
    }
    function mul(P,k){let R=null;for(const bit of k.toString(2)){R=add(R,R);if(bit==="1")R=add(R,P);}return R;}
    const Q=mul([x,y],s);
    need(Q!==null&&mul(Q,q)===null,"point order witness");
    return q;
  }
  let cur=BigInt(expected);
  if(!Array.isArray(certificate))need(cur===certificate,"integer certificate mismatch");
  else for(const row of certificate){
    need(row.length===5&&row[0]===cur&&row[4].length===2,"broken chain");
    cur=ellipticStep(row);
  }
  need(cur<2n**64n&&leafPrime(cur),"uncertified chain leaf");
  return {steps:Array.isArray(certificate)?certificate.length:0,leaf:cur.toString()};
}
function parseGp(text){
  // The GP output contains only canonical integer lists. Reject every other token.
  if(!/^\s*[\[\]\d,\s-]+\s*$/.test(text))throw Error("invalid GP vector");
  function revive(o){return Array.isArray(o)?o.map(revive):BigInt(o);}
  return revive(JSON.parse(text.replace(/-?\d+/g,v=>JSON.stringify(v))));
}
module.exports={parseGp,verifyEcpp};
if(require.main===module){
  const fs=require("node:fs");
  const {makePrimeTable}=require("./inverse-norm-search");
  const hints=JSON.parse(fs.readFileSync(require.resolve("./cunningham-factor-hints.json"),"utf8"));
  const leaves=makePrimeTable(Object.values(hints).flat()),verified={};
  const log=fs.readFileSync(process.argv[2],"utf8").split(/\r?\n/);
  for(const line of log){
    const match=line.match(/^ECPP (\d+) (.*)$/);
    if(!match)continue;
    if(verified[match[1]])throw Error("repeated candidate in certificate log");
    verified[match[1]]=verifyEcpp(match[1],parseGp(match[2]),leaves.prove);
  }
  const ends=log.filter(s=>/^CERTIFICATE_RUN_COMPLETE \d+$/.test(s));
  if(ends.length!==1||Number(ends[0].split(" ")[1])!==Object.keys(verified).length)throw Error("certificate count mismatch");
  console.log(JSON.stringify({verified,leafCertificates:Object.fromEntries(leaves.table)},null,2));
}
