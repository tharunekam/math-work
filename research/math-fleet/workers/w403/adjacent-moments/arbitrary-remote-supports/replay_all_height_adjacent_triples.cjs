'use strict';
// Independent one-sided mantissa and three-term reciprocal comparison.
const limit=13333335, q=1n<<70n, u=1n<<64n, u2=u*u;
const cases=[];
const abs=z=>z<0n?-z:z;
const ceilDiv=(z,d)=>(z+d-1n)/d;
function ordinary(rows) {
  let v=1n, fac=1n;
  for(let i=1;i<rows.length;i++) {fac*=BigInt(i);v+=fac*rows[i];}
  return v;
}
function fixed(a,pair) {
  const w=1n<<BigInt(a);
  const target=pair?1n+9n*w+24n*w*w:1n+3n*w;
  const rows=[1n], selected=[];
  for(let e=1;e<=64;e++) {
    if(((abs(target-ordinary(rows))>>BigInt(e))&1n)===0n)continue;
    selected.push(e);rows.push(0n);
    for(let j=rows.length-1;j>0;j--)rows[j]+=(1n<<BigInt(e))*rows[j-1];
  }
  if((target-ordinary(rows))%(2n*u)!==0n)throw Error('low decoder');
  let mass=0n,two=0n;
  for(const e of selected){const w=u>>BigInt(e);two+=mass*w;mass+=w;}
  const inv=q>>BigInt(a), base=pair?60n*q+18n*inv+(3n*q>>(BigInt(2*a+1))):60n*q+12n*inv;
  for(const s of [5,6]){
    if(base%(1n<<BigInt(s))!==0n)throw Error('nonintegral scaled center');
    cases.push({center:base>>BigInt(s),a,pair,s,mass,two});
  }
}
for(let a=1;a<=13;a++){fixed(a,false);fixed(a,true);}
cases.sort((a,b)=>a.center<b.center?-1:a.center>b.center?1:0);
const lowerBound=x=>{let l=0,r=cases.length;while(l<r){const c=(l+r)>>1;if(cases[c].center<x)l=c+1;else r=c;}return l;};
let z=q,tested=0,coarse=0,survivors=[],minMargin=null;
for(let m=2;m<=limit;m++){
  const mm=BigInt(m), mult=z*mm;
  let shift=31-Math.clz32(m);
  if(mult>=(q<<BigInt(shift+1)))shift++;
  z=ceilDiv(mult,1n<<BigInt(shift));
  if((m&1)===0||m<2003)continue;
  tested++;
  const lo=z-3n*mm,hi=z+ceilDiv(z,mm-1n);
  for(let i=lowerBound(lo-1n);i<cases.length&&cases[i].center<=hi;i++){
    const t=cases[i];coarse++;
    const ad=mm*(mm-1n)*u2;
    const av=ad+t.mass*u*(mm-1n)+t.two;
    const ax=av+u*mm+ceilDiv(u2,mm);
    const left=lo*av-(t.center+1n)*ad, right=t.center*ad-z*ax;
    const margin=(left>right?left:right)/ad;
    if(left<=0n&&right<=0n)survivors.push([m,t.a,t.pair,t.s]);
    if(minMargin===null||margin<minMargin[0])minMargin=[margin,m,t.a,t.pair,t.s];
  }
}
if(survivors.length||tested!==(limit-2003)/2+1)throw Error(JSON.stringify(survivors));
process.stdout.write(JSON.stringify({precision:70,ordinaryPrefixWidth:64,tested,coarse,
  minScaledSeparation:[String(minMargin[0]),...minMargin.slice(1)],survivors},null,2)+'\n');
