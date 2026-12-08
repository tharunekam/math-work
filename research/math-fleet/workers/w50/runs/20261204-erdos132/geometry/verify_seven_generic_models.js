"use strict";
const {circleField,rationalCircleField,offaxisCircleFamily,axialCircleFamily,candidatesAtAtoms,extendRootAtoms}=require("./verify_eight_seven_chords.js");
function sevenGeneric(chart){
  const {h,sites}=chart,k=1+Math.max(...sites.map(t=>t[0]));
  const miss=Array.from({length:k*h},(_,i)=>i).filter(i=>!sites.some(([l,j])=>l*h+j===i));
  const off=offaxisCircleFamily(h,k,miss,h<3?rationalCircleField(h):circleField(h),7);
  const ring=circleField(2*h),axisRing=h===1?rationalCircleField(2):ring;
  const records=[];let seeds=0;
  for(let a=0;a<=2*(k-1);a++)for(let j=0;j<h;j++){
    const v=axialCircleFamily(h,k,miss,a,j,axisRing,7);if(!v)continue;seeds+=v.seeds;
    for(const r of v.records)records.push({...r,axis:a,phase:j});
  }
  const data={h,k,miss,pinnedCount:7,results:records},atoms=candidatesAtAtoms(data,ring);
  const end=extendRootAtoms({...data,a:atoms},ring);
  return {h,k,miss,old:off.old,offAxisSeeds:off.total,offAxisRoots:off.polynomials,axialSeeds:seeds,axialRecords:records.length,atoms:atoms.length,
    bounds:end.reduce((a,v)=>(a[v.maximum]=(a[v.maximum]||0)+1,a),{}),maximumAxial:Math.max(8,...end.map(v=>v.maximum))};
}
const charts=require("./seven-angular-charts.json").charts.continuous;
const [first=0,stride=1]=process.argv.slice(2).map(Number);
if(first<0||first>=stride||!Number.isInteger(first)||!Number.isInteger(stride))throw Error("invalid chart shard");
for(let i=first;i<charts.length;i+=stride)console.log(JSON.stringify({index:i,...sevenGeneric(charts[i])}));
