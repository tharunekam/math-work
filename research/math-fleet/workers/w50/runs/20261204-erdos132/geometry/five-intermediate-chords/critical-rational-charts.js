'use strict';
const {cyclicPinField}=require('./cyclic-field.js'),{fieldHostBank}=require('./field-host-bank.js');
function criticalRationalCharts(info){
 const K=cyclicPinField(6,[0,1,2,3,4]),rows=[];
 const rot=([x,y],j)=>[[x,y],[-y,x],[-x,-y],[y,-x]][(j%4+4)%4];
 if(info.chart.h!==4)throw Error('fourth-root frame required');
 for(const r of info.critical){
  const f=r.p.split(';').map(v=>v.split(',').map(Number)),[a,b,c]=f;
  if(f.length!==3||f.some(t=>t.length!==4)||b.some(Boolean)||a[1]||a[3]||c.slice(1).some(Boolean)||c[0]<=0||a[0]**2+a[2]**2!==c[0]**2)throw Error('critical phase is not a rational unit number');
  const den=c[0],phase=[-a[0],-a[2]],pins=info.chart.sites.map(([l,j])=>{if(l!==0&&l!==1)throw Error('unexpected marked layer');return rot(l?phase:[den,0],j);});
  const g=fieldHostBank(K,pins.map(q=>q.map(K.C)),K.C(den**2),K.I);
  rows.push({p:r.p,phase,den,pins,positions:g.positions,nodes:g.nodes,maximum:g.max,bad:g.bad});
 }
 return {i:info.i,cases:rows.length,maximum:Math.max(...rows.map(r=>r.maximum)),rows};
}
module.exports={criticalRationalCharts};
if(require.main===module)console.log(JSON.stringify(criticalRationalCharts(require('./six-continuous/'+Number(process.argv[2])+'-critical.json'))));
