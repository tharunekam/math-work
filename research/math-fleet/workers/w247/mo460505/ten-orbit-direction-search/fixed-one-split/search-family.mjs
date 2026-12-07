import assert from 'node:assert/strict';
import fs from 'node:fs';
import {c10PairTables,c10SplitMatrices,splitShapeEach,parityConstraint,actual10Search,decorateC10,iso} from './verify.mjs';
import {buildSearch,targetOrder} from './offset-search.mjs';

function representatives(M,each,signTest){
  const canonicalRows=v=>v.slice(0,8).sort().concat(v.slice(8).sort()).join('/');
  const code=canonicalRows(M.map(r=>r.join(''))),id=[0,1,2,3,4,5],sym=[];
  for(let k=0;k<16;k++){
    const a=k&1,b=k>>1&1,c=k>>2&1,s=k>>3&1;
    const p=[a,1-a,2+2*s+b,3+2*s-b,4-2*s+c,5-2*s-c];
    if(canonicalRows(M.map(r=>p.map(j=>r[j]).join('')))===code)sym.push(p);
  }
  const seen=new Set,cells=new Map,signs=new Map,shapes=[];let raw=0,parity=0;
  function norm(q,u){
    const k=q.join(',')+':'+u;if(cells.has(k))return cells.get(k);
    const v=q.map(x=>u*x%10),z=v.map(x=>v.map(y=>(y+10-x)%10).sort((a,b)=>a-b).join('')).sort()[0]||'';
    cells.set(k,z);return z;
  }
  each(M,cols=>{
    raw++;
    const key=cols.slice(0,2).map(c=>c.map(([s])=>Math.abs(s.reduce((v,x)=>v+(x%2?-1:1),0))).join('')).join('/');
    const get=()=>M.map((r,i)=>cols.map(s=>s[i][0]));
    if(!signs.has(key))signs.set(key,signTest(M,get())[0]);
    if(!signs.get(key))return;parity++;
    const signature=(p,u)=>canonicalRows(M.map((r,i)=>p.map(j=>r[j]).join('')+'@'+p.map(j=>norm(cols[j][i][0],u)).join('.')));
    if(seen.has(signature(id,1)))return;
    for(const p of sym)for(const u of [1,3,7,9])seen.add(signature(p,u));
    shapes.push(get());
  });
  return{raw,parity,shapes};
}

const args=process.argv.slice(2);
const lo=Number(args[0]),hi=Number(args[1]);
assert(Number.isInteger(lo)&&Number.isInteger(hi)&&lo>=0&&lo<hi&&hi<=1183);
const receipt=JSON.parse(fs.readFileSync(new URL('./matrix-receipt.json',import.meta.url))).parity;
const known=JSON.parse(fs.readFileSync(new URL('./BHR.json',import.meta.url))).C;
const keys=c10SplitMatrices(c10PairTables(true).all).keys.sort();assert.equal(keys.length,1183);
for(let j=lo;j<hi;j++){
  const M=keys[j].split(/[;/]/).map(s=>[...s].map(Number));
  const q=representatives(M,splitShapeEach,parityConstraint);
  assert.equal(q.raw,receipt[j].raw);assert.equal(q.parity,receipt[j].accepted);
  const report={j,raw:q.raw,passParity:q.parity,reps:q.shapes.length,nodes:0,regular:0,physical:0,known:0};
  const edgeCache=new Map();
  for(const [index,S] of q.shapes.entries()){
    const {least,order}=targetOrder(S,edgeCache);
    if(!least)continue;
    const ans=buildSearch(M,S,order,X=>{
      const d=decorateC10(M,S,X);report.physical+=d.P.length;
      for(let k=0;k<d.P.length;k++){
        const blocks=d.P[k],p=iso(blocks,known).solutions[0];
        if(p){report.known++;continue;}
        report.distinctFromBHR={index,shape:S,offsets:X.map(r=>r.slice()),marks:d.K[k],blocks};
        return true;
      }
      return false;
    });
    report.nodes+=ans.nodes;report.regular+=ans.regular;
    if(j===0&&index===0||j===122&&index===0||j===406&&index===0||j===1080&&index===0){
      const direct=actual10Search(M,S,order,-1,Infinity,6,()=>false);
      assert.equal(direct.stats.nodes,ans.nodes);assert.equal(direct.stats.leaves,ans.regular);
    }
    if(ans.stop)break;
  }
  console.log(JSON.stringify(report));
  if(report.distinctFromBHR)break;
}
