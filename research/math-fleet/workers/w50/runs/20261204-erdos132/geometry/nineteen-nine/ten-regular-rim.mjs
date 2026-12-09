import {ringTable} from './eleven-regular-rim.mjs';
import {realCyclotomic} from '../../certificates/fourteen-core-through-24/polygon-real.mjs';
function countHost(table,holes) {
 const pins=table.pins.filter((_,i)=>!holes.includes(i)),old=table.old;
 let sites=[...pins,...table.options.filter(p=>{
  let newColors=new Set(pins.map(q=>table.dist(q,p)).filter(x=>!old.has(x)));return newColors.size<=9-old.size;
 })];const id=new Map();const get=x=>{if(!id.has(x))id.set(x,id.size);return id.get(x)};
 const rows=sites.map((p,i)=>sites.slice(0,i).map(q=>get(table.dist(p,q))));
 const freq=new Int16Array(id.size),sel=Array.from({length:pins.length},(_,i)=>i),counts={};
 for(const i of sel)for(const c of rows[i])freq[c]++;
 function search(j,C){
  counts[sel.length]=(counts[sel.length]||0)+1;
  for(let i=j;i<sites.length;i++){
   let k=0;for(const u of sel)if(!freq[rows[i][u]]++)k++;
   if(C+k<=9){sel.push(i);search(i+1,C+k);sel.pop();}
   for(const u of sel)freq[rows[i][u]]--;
  }
 }
 search(pins.length,old.size);return {holes,eligible:sites.length-pins.length,counts};
}

const records=[];
for(let n=10;n<=19;n++){
 const q=ringTable(n,10,realCyclotomic,undefined,n<=11);
 const holes=n===10?[[]]:n===11?[[],[0]]:n===12?[[],[0],...Array.from({length:6},(_,j)=>[0,j+1])]:[];
 records.push({n,mode:n<=11?'at least two different old spokes or center':'all',exterior:q.options.length,subrims:holes.map(v=>countHost(q,v))});
}
const palettes={};
for(let mask=(1<<10)-1;mask<1<<20;){
 const steps=[];for(let k=1;k<=10;k++)if(mask&((mask<<k)|(mask>>(20-k))))steps.push(k);
 if(steps.length<=9){const key=steps.join(',');palettes[key]=(palettes[key]||0)+1;}
 const low=mask&-mask,r=mask+low;mask=r|(((r^mask)>>2)/low);
}
for(const [key,count] of Object.entries(palettes)){
 const steps=key.split(',').map(Number);
 if(steps.length<6){if(key!=='2,4,6,8,10'||count!==2)throw Error('uncalibrated 20-gon host');continue;}
 const q=ringTable(20,10,realCyclotomic,steps);records.push({n:20,steps,count,exterior:q.options.length});
}
console.log(JSON.stringify(records,null,2));
