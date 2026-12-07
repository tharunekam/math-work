"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const receipt=JSON.parse(fs.readFileSync(path.join(__dirname,"rank-five-final-tip-obstructions.json"),"utf8"));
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
 for(let u=t;u<=cap;u*=P)for(let v=u;v<=cap;v*=F){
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
for(const row of receipt.tip_certificates){
  assert.deepEqual(checkTipSatellite(row.tip),row);
  console.log(row);
}
