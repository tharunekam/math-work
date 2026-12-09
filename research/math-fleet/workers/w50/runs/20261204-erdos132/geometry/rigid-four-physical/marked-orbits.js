'use strict';
function chartOrbits(models,source,palette=3){
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 function hues(M){
  const N=M.torsion,H=[],labels=[];
  for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){
   const delta=i===0?0:Math.abs(M.pins[i-1][1]-M.pins[j-1][1]),d=Math.min(delta,N-delta);
   const key=i===0||6*d===N?'radius':'chord-'+d;
   if(!H.includes(key))H.push(key);labels.push([i,j,H.indexOf(key)]);
  }
  if(H.length!==palette)throw Error('rigid palette');return labels;
 }
 const L=models.map(hues),q=new Map(source.map(v=>[v.model+'/'+v.chart,v]));
 const classes=new Map();
 for(const z of source){const m=z.model,N=models[m].torsion,options=[];
  for(let j=0;j<models.length;j++){if(models[j].torsion!==N)continue;
    for(let k=1;k<N;k++)if(gcd(k,N)===1)for(let t=0;t<N;t++){
     const image=[0,...models[m].pins.map(v=>models[j].pins.findIndex(w=>w[1]===(k*v[1]+t)%N)+1)];
     if(image.slice(1).includes(0))continue;
     const h=Array(palette);for(const [a,b,e] of L[m]){const [i,l]=[image[a],image[b]].sort((x,y)=>x-y);
       const target=L[j].find(v=>v[0]===i&&v[1]===l)[2];if(h[e]!==undefined&&h[e]!==target)throw Error('hue image');h[e]=target;}
     const [kind,ia,ib]=z.chart.split('-');const a=Number(ia),b=Number(ib);
     const name=kind==='circle'?'circle-'+image[a]+'-'+h[b]:'axis-'+[image[a],image[b]].sort((a,b)=>a-b).join('-');
     const dest=q.get(j+'/'+name);if(!dest||dest.colors!==z.colors||dest.outcome!==z.outcome)throw Error('inconsistent chart transport');
     options.push({model:j,chart:name,unitPower:k,rotation:t});
    }
  }
  options.sort((a,b)=>a.model-b.model||a.chart.localeCompare(b.chart)||a.unitPower-b.unitPower||a.rotation-b.rotation);
  const best=options[0],key=best.model+'/'+best.chart;
  if(!classes.has(key))classes.set(key,{model:best.model,chart:best.chart,colors:z.colors,outcome:z.outcome,images:[]});
  classes.get(key).images.push({source:[m,z.chart],toRepresentative:[best.unitPower,best.rotation]});
 }
 return [...classes.values()].sort((a,b)=>a.model-b.model||a.chart.localeCompare(b.chart));
}
function catalogue(models){
 const {chart}=require('../rigid-three-physical/seven-prime.js'),src=[];
 for(let i=0;i<models.length;i++){const names=[];
  for(let a=0;a<5;a++){for(let j=a+1;j<5;j++)names.push('axis-'+a+'-'+j);for(let j=0;j<4;j++)names.push('circle-'+a+'-'+j);}
  for(const name of names){const s=chart(models[i],name,null);src.push({model:i,chart:name,colors:s.H.length,outcome:s.allBad?'marked-line-or-circle-degeneracy':'graded'});}
 }
 return chartOrbits(models,src,4);
}
module.exports={chartOrbits,catalogue};
if(require.main===module){const fs=require('node:fs');console.log(JSON.stringify(catalogue(JSON.parse(fs.readFileSync('../center-four-rim/rigid-four-models.json')))));}
