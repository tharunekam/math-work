import {readFileSync,writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {prepare} from './screen-bare-p1.mjs';
import {findAmbientObstruction,replayAmbientWitness} from './ambient-generation.mjs';
export function periodOrbits(A,initial,models,mask){
  const {axis,plus,minus,rep,neg}=A,rows=new Map(),signed=new Map(initial);
  const holes=new Set([...signed.values()].filter(t=>t).map(t=>rep[t]));
  for(const {period,points} of models){
    const groups=new Map(),inside=new Set(points);for(let i=1;i<points.length;i++)for(let j=0;j<i;j++){
      const x=points[i],y=points[j],d=axis(x,y);if(!groups.has(d))groups.set(d,[]);groups.get(d).push(plus(x,y));
    }
    for(const [d,pairs] of groups)if(!signed.has(d))for(const z of points){
      const t=plus(pairs[0],z);if(t===d||t===neg[d]||!t&&holes.has(d)||t&&signed.get(rep[t])===0||!pairs.every(s=>inside.has(minus(t,s))))continue;
      const axes=[...new Set([d,rep[plus(d,t)],rep[minus(d,t)]])].sort((a,b)=>a-b);
      if(axes.some(e=>signed.has(e)&&signed.get(e)!==t||mask[(e*2187+t)>>3]&(1<<((e*2187+t)&7))))continue;
      const key=axes.join()+','+t;if(!rows.has(key))rows.set(key,{axes,t,periods:new Set()});rows.get(key).periods.add(period);
    }
  }
  return [...rows.values()].map(r=>({...r,periods:[...r.periods].sort((a,b)=>a-b)})).sort((a,b)=>a.axes[0]-b.axes[0]||a.t-b.t);
}
export function screenIndependentOrbits(A,initial,rows,start,end){
 const exclusions=[];
 for(let i=start;i<end;i++){
  const {axes,t}=rows[i],signs=[...initial,...axes.map(d=>[d,t])];
  const q=findAmbientObstruction(A,signs,1);
  if(q.witnesses.length){const witness=q.witnesses[0];replayAmbientWitness(A,signs,witness);exclusions.push({i,axes,t,witness});}
 }
 return {total:rows.length,start,end,exclusions};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [census,start,end,out]=process.argv.slice(2),c=prepare(),mask=Buffer.from(c.absolute);
 for(const d of [148,1266,1297]){const k=d*2187+1834;mask[k>>3]|=1<<(k&7);}
 const models=JSON.parse(readFileSync(census)).survivors.filter(m=>[85,382,383,456,458,481].includes(m.period));
 const rows=periodOrbits(c.A,c.initial,models,mask),lo=Number(start),hi=Number(end);
 if(!out||rows.length!==2257||!Number.isSafeInteger(lo)||!Number.isSafeInteger(hi)||lo<0||hi>rows.length||lo>=hi)throw Error('Invalid [start,end)');
 writeFileSync(out,JSON.stringify(screenIndependentOrbits(c.A,c.initial,rows,lo,hi))+'\n');
}
