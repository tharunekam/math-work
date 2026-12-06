import { createHash } from 'node:crypto';
import { mkdir, writeFile } from 'node:fs/promises';
import { gzipSync } from 'node:zlib';
import { solveRecord } from './origin-catalog.mjs';

const source='6fedd3ab463a70e52061ebc0b04832ad19fd2e01';
const start=Number(process.argv[2] || 0),end=Number(process.argv[3] || 50);
if(!Number.isInteger(start)||!Number.isInteger(end)||start<0||end>50||start>=end)throw Error('Invalid inclusive/exclusive catalog chunk interval');
await mkdir('catalog-output',{recursive:true});
const summary={source,start,end,ranks:{1:0,2:0},eligible:0,candidates:[],failures:[],chunks:[]};
for(let i=start;i<end;i++){
 const name=String(10000*i).padStart(5,'0')+'-'+String(10000*i+9999).padStart(5,'0');
 const url='https://raw.githubusercontent.com/JohnCremona/ecdata/'+source+'/allgens/allgens.'+name;
 let bytes;
 for(let attempt=1;attempt<=3;attempt++){
  try{const input=await fetch(url,{signal:AbortSignal.timeout(120000)});if(!input.ok)throw Error('HTTP '+input.status);bytes=Buffer.from(await input.arrayBuffer());break;}
  catch(error){if(attempt===3)throw Error('Read '+name+': '+error);await new Promise(r=>setTimeout(r,attempt*2000));}
 }
 const filtered=bytes.toString('utf8').trim().split(/\r?\n/).filter(line=>/ [12] \[2,(?:2|4|6|8)\] /.test(line));
 const rows=[];
 for(const line of filtered){
  const fields=line.split(' '),label=fields.slice(0,3).join('');
  try{
   const row=solveRecord(line);rows.push(row);summary.ranks[Number(fields[4])]++;summary.eligible+=row.eligible.length;
   if(row.five.length){summary.candidates.push({label,charts:row.five});console.log(JSON.stringify({label,charts:row.five}));}
  }catch(error){const record={label,error:String(error)};summary.failures.push(record);console.error(JSON.stringify(record));}
 }
 const output=Buffer.from(rows.map(row=>JSON.stringify(row)).join('\n')+'\n');
 await writeFile('catalog-output/'+name+'.jsonl.gz',gzipSync(output));
 const chunk={name,records:filtered.length,complete:rows.length,inputSHA256:createHash('sha256').update(bytes).digest('hex'),outputSHA256:createHash('sha256').update(output).digest('hex')};
 summary.chunks.push(chunk);console.log(JSON.stringify(chunk));await writeFile('catalog-output/summary.json',JSON.stringify(summary,null,2)+'\n');
}
if(start===0&&end===50&&(!summary.failures.length)&&(summary.ranks[1]!==50628||summary.ranks[2]!==6097))throw Error('Catalog count mismatch');
if(summary.failures.length)throw Error(summary.failures.length+' incomplete rank/LLL calculations, see summary');
