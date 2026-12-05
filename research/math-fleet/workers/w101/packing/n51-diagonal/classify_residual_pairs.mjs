import {sideMasks,globalLines} from './inventory_area_and_scan.mjs';
import {eventBox} from './fixed_oblong_event_box.mjs';
import fs from 'node:fs';
function classifyPairList(records,limit,sideMasks,globalLines,eventBox){const cache=new Map,rows=[],solutions=[];for(const [mask,sides,path,original] of records){let total=0,scans=0,unresolved=[],success=[];
  for(const a of sideMasks(mask,sides[0])){total++;const other=(BigInt('0x'+mask)^BigInt('0x'+a)).toString(16);
   const count=h=>BigInt('0x'+h).toString(2).replace(/0/g,'').length;if(count(other)<7||!globalLines(sides[0],a,false)||!globalLines(sides[1],other,false))continue;
   scans++;const pair=[[a,sides[0]],[other,sides[1]]].sort((x,y)=>count(x[0])-count(y[0]));const truth=[];
   for(const [h,s]of pair){const key=h+':'+s;if(!cache.has(key)){const r=eventBox(s,s,h,limit);cache.set(key,[r.status,r.visits,r.roots,r.complete,r.solution]);}
    truth.push(cache.get(key));if(truth.at(-1)[0]==='excluded')break;}
   if(truth.some(x=>x[0]==='excluded'))continue;if(truth.every(x=>x[0]==='witness')){success.push(pair);solutions.push([path,pair,truth]);}else unresolved.push(pair);}
  rows.push([mask,sides,path,original,total,scans,unresolved,success]);}
 return {rows,cache:[...cache],solutions};}
export {classifyPairList};
if (process.argv[1] && import.meta.url.endsWith(process.argv[1])) {
 const [file,limit]=process.argv.slice(2);
 console.log(JSON.stringify(classifyPairList(JSON.parse(fs.readFileSync(file,'utf8')),Number(limit),sideMasks,globalLines,eventBox)));
}
