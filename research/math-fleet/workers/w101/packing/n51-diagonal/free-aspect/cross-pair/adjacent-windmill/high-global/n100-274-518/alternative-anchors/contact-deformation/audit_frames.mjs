import fs from 'node:fs';
import path from 'node:path';
import {gzipSync} from 'node:zlib';
import {enumerateFrames} from './exact_frames.mjs';
const [first,count,budget]=process.argv.slice(2).map(Number);
if(!Number.isSafeInteger(first)||!Number.isSafeInteger(count)||!Number.isSafeInteger(budget)||first<0||count<1||budget<1)throw Error('usage: sortedOffset count pairLimit');
const data=JSON.parse(fs.readFileSync('topology-representatives.json','utf8'));
const sorted=data.map((r,i)=>[i,r]).sort((a,b)=>a[1][4].length-b[1][4].length||a[0]-b[0]).slice(first,first+count);
const targets=[518,530,562,574],results=new Map(targets.map(t=>[t,new Map()])),checks=[],controls=[],capped=[];
for(const [rep,[src,blob,loc,s,tiles]] of sorted){
  const poses=tiles.map(r=>r.slice(1)),origMap=new Map();
  const checkSource=rep%17===0&&poses.length<=24;
  const consume={
    has(t,id){return results.get(t)?.has(id)??origMap.has(id);},
    add(t,id,board){
      const dest=results.get(t);
      if(dest){if(!dest.has(id))dest.set(id,[rep,board]);}else origMap.set(id,true);
    }
  };
  const report=enumerateFrames(poses,s,[...new Set(checkSource?[...targets,s]:targets)],consume,budget);
  if(checkSource){const rec=report.rows.find(r=>r[0]===s);
    if(rec[1]===rec[2]&&!report.originals.includes(s))throw Error('source sign failed for graph '+rep);
    controls.push([rep,s,rec,report.originals.includes(s)]);}
  checks.push([rep,poses.length,report.rows.filter(r=>targets.includes(r[0]))]);
  for(const row of report.rows)if(row[1]!==row[2])capped.push([rep,row[0],row[1],row[2]]);
}
const dir='orientation-results';fs.mkdirSync(dir,{recursive:true});
const fname=path.join(dir,'scanned-'+String(first).padStart(4,'0')+'-'+count+'.json.gz');
const cert={first,count,budget,checked:checks,controls,capped,panels:Object.fromEntries([...results].map(([s,m])=>[s,[...m.values()]]))};
const temp=fname+'.tmp';fs.writeFileSync(temp,gzipSync(JSON.stringify(cert)+'\n',{level:3}));fs.renameSync(temp,fname);
console.log(JSON.stringify({first,count:sorted.length,capped:capped.length,positiveInventories:Object.fromEntries([...results].map(([s,m])=>[s,m.size])),controlCount:controls.length}));
