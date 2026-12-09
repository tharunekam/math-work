import {ringTable} from './eleven-regular-rim.mjs';
import {realCyclotomic} from '../../certificates/fourteen-core-through-24/polygon-real.mjs';
import family from '../verify_eight_seven_chords.js';

const rows=[];
for(const n of [14,15,16,17,18]){
 const kinds=new Map();
 for(let mask=(1<<8)-1;mask<1<<n;){
  const steps=[];for(let j=1;j<=n>>1;j++)if(mask&((mask<<j)|(mask>>(n-j))))steps.push(j);
  if(steps.length===7)kinds.set(steps.join(','),steps);
  const low=mask&-mask,next=mask+low;mask=next|(((next^mask)>>2)/low);
 }
 for(const steps of kinds.values()){
  const t=ringTable(n,8,realCyclotomic,steps,false,7);
  if(t.options.some(q=>q.b.p.length))throw Error('noncentral nonhost position');
  rows.push({n,steps,matched:t.first,located:t.located,center:t.options.length});
 }
}
const R=family.circleField(4),axes=[];
for(let a=0;a<=6;a++)for(let p=0;p<2;p++){
 const q=family.axialCircleFamily(2,4,[],a,p,R,8,false,0);if(!q)continue;
 if(q.records.length)throw Error('noncentral noncircular point on antipodal progression axis');
 axes.push({axis:a,phase:p,seeds:q.seeds});
}
console.log(JSON.stringify({rows,axes}));
