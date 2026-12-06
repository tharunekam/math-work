'use strict';
const {approximate,grams}=require('./cutoff-350-calibration');
const {natLower}=require('./cutoff-350-small');
const {verify:entryMoments}=require('./natural-entry-moments');
const {dimension:siteGeometry}=require('./natural-cubic-geometry');
const {dimension:minorBounds}=require('./natural-omitted-signed-cubic');
function verify(n) {
  const C=1000001n,D=1000000n;
  const en=(C*C-D*D)*100000001n,ed=D*D*100000000n;
  const gram=grams(approximate(n));
  const lower=gram.map(([p,q],i)=>Number(100000n*(p*ed-BigInt(2*i+2)*en*q)/(q*ed)));
  const upper=gram.map(([p,q],i)=>Number((100000n*(p*ed+BigInt(2*i+2)*en*q)+q*ed-1n)/(q*ed)));
  if(lower[0]<31087 || lower[1]<6519 || upper[0]>31500) throw Error('paired inputs at '+n);
  const entry=entryMoments(n,n).upperBillionths;
  const candidates=[14,16,18,20,22,24].filter(k=>k<n-5);
  const hs=candidates.map(k=>natLower(n,k,upper[0],0));
  const floor=Math.max(...hs.map(([p,q])=>Number(100n*p/q)));
  if(floor<1)throw Error('positive natural lower');
  const site=siteGeometry(n);
  const stats={fourthTraceUpperUnits:upper[1],secondTraceUnits:upper[0],secondTraceLowerUnits:lower[0],entryUnits:site.entryUnits,
    rowUpperUnits:site.rowUpperUnits,rowLowerUnits:site.rowLowerUnits,permanentLowerHundredths:floor,site};
  const rows=[18,20,22,24,26,28,30,32].filter(k=>k<n-5).map(k=>minorBounds(n,k,stats));
  const best={};
  for(const p of ['K1','K2','halfRange2']) {
    const row=rows.reduce((a,b)=>a[p]<b[p]?a:b);
    best[p]={upper:row[p],cut:row.cutoff};
  }
  return {order:n,stats,traceLower:lower,traceUpper:upper,entryMoments:entry,best};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(Number(process.argv[2])),null,2));
