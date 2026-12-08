'use strict';
function canonicalHost(chart) {
  const {h, P} = chart;
  const mod = v => ((v % h) + h) % h;
  const cmp = (a,b) => a[0]-b[0] || a[1]-b[1] || a[2]-b[2];
  let key = null, frame = null;
  for (let i=0;i<P.length;i++) for (let j=0;j<P.length;j++) for (let k=0;k<P.length;k++) {
    const A=P[i], B=P[j].map((q,l)=>q-A[l]), C=P[k].map((q,l)=>q-A[l]);
    const det=B[0]*C[1]-B[1]*C[0];
    if (Math.abs(det)!==1) continue;
    for (const sign of (h>2?[1,-1]:[1])) {
      const sites=P.map(([x,y,z],index)=>{
        const m=((x-A[0])*C[1]-(y-A[1])*C[0])/det;
        const n=(B[0]*(y-A[1])-B[1]*(x-A[0]))/det;
        return {site:[m,n,(4/h)*mod(sign*(z-A[2]-m*B[2]-n*C[2]))],index};
      }).sort((a,b)=>cmp(a.site,b.site));
      const candidate=JSON.stringify([4,...sites.map(q=>q.site)]);
      if(key===null||candidate<key){key=candidate;frame={origin:i,first:j,second:k,sign,permutation:sites.map(q=>q.index)};}
    }
  }
  if(key===null)throw Error('no primitive three-site frame');
  return {key,frame};
}
function inventory(charts){
  const reps=new Map(),witnesses=[];
  for(const [i,chart] of charts.entries()){
    const {key,frame}=canonicalHost(chart);
    if(!reps.has(key))reps.set(key,{representative:i,oldSquares:chart.H.length,sectionIndices:[],canonicalSites:JSON.parse(key)});
    const row=reps.get(key);if(row.oldSquares!==chart.H.length)throw Error('mismatched palette count');
    row.sectionIndices.push(i);witnesses.push({index:i,representative:row.representative,...frame});
  }
  return {sections:charts.length,classes:[...reps.values()],witnesses};
}
module.exports={canonicalHost,inventory};
if(require.main===module){
  const {torus}=require('./six-higher-torus-charts.js');
  const data=require('./six-circular-angular-sections.json');
  console.log(JSON.stringify(inventory(data.higherSections.map(torus)),null,2));
}
