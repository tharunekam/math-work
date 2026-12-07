import fs from 'node:fs';
import crypto from 'node:crypto';
import zlib from 'node:zlib';
import assert from 'node:assert/strict';

const [, , boundaryFile, projectionFile, out]=process.argv;
const data=JSON.parse(fs.readFileSync(boundaryFile,'utf8'));
const projection=JSON.parse(fs.readFileSync(projectionFile,'utf8'));
const ABC=Array.from({length:2187},(_,x)=>Array.from({length:7},(_,i)=>Math.floor(x/(3**i))%3));
function vector(c){return c.reduce((v,x,i)=>v+3**i*((x%3+3)%3),0);}
function add(a,b){return vector(ABC[a].map((x,i)=>x+ABC[b][i]));}
function sub(a,b){return vector(ABC[a].map((x,i)=>x-ABC[b][i]));}
function rep(a){return Math.min(a,sub(0,a));}
function rankTwo(a,b){const points=new Set;for(let i=0;i<3;i++)for(let j=0;j<3;j++){
  let z=vector(ABC[a].map((x,k)=>i*x+j*ABC[b][k]));if(z)points.add(rep(z));}
  assert.equal(points.size,4);return [...points].sort((x,y)=>x-y);
}
const hash=raw=>crypto.createHash('sha256').update(raw).digest('hex');
const rows=data.alternatives.map(r=>({id:r.id,table:new Map(r.cells)}));
const result=[];let encounters=0;
for(const [key] of projection.families){
  const d=Math.floor(key/2187), t=key%2187;assert.notEqual(t,0);
  const support=rankTwo(d,t),arms=[d,rep(add(d,t)),rep(sub(d,t))].sort((x,y)=>x-y);
  assert.equal(arms[0],d);assert.deepEqual(support,[...arms,rep(t)].sort((x,y)=>x-y));
  const witnesses=[];
  for(const row of rows){
    const clash=arms.find(p=>row.table.has(p)&&row.table.get(p)!==t);
    if(clash!==undefined){witnesses.push([row.id,0,clash,row.table.get(clash)]);continue;}
    const contact=support.find(p=>row.table.has(p)&&row.table.get(p)!==0);
    assert.notEqual(contact,undefined,'missing native nonshort contact');
    const missing=arms.find(p=>row.table.get(p)!==t);
    assert.notEqual(missing,undefined,'native alternative actually carries');
    witnesses.push([row.id,1,contact,missing]);encounters++;
  }
  result.push({key,support,arms,witnesses});
}
const emitted=JSON.stringify(result)+'\n';
const obj={scope:'Conditional on D393=1865. One witness for each of all 15 original choices, with no search in their descendants.',codec:'[row ID,0,axis,original total] conflicts with the proposed signed total on that axis; [row ID,1,existing nonshort support axis,missing long axis] forces the native plane to carry the candidate and contradicts its signed table.',native_ids:rows.map(r=>r.id),families:result.length,case_checks:result.length*rows.length,direct_mismatches:result.length*rows.length-encounters,forced_host_mismatches:encounters,records_sha256:hash(emitted),records_zlib_base64:zlib.deflateSync(emitted).toString('base64')};
fs.writeFileSync(out,JSON.stringify(obj)+'\n');console.log(JSON.stringify({...obj,records_zlib_base64:undefined}));
