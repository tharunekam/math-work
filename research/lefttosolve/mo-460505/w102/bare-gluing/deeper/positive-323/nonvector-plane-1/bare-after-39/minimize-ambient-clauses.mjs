import {readFileSync,writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {prepare} from './screen-bare-p1.mjs';
import {extractAmbientClauses} from './extract-unconditional-ambient-clauses.mjs';
import {makeAmbientProbe} from './ambient-witness-cache.mjs';
import {findAmbientObstruction,replayAmbientWitness} from './ambient-generation.mjs';
export function minimizeAmbientClauseBank(A,initial,all,start,end,cacheProbe,extract,check,exhaustive=null){
  const seeds=all.map(r=>r.witness.seed),probe=cacheProbe(exhaustive||(()=>({witnesses:[]})),seeds),rows=[];
  function signs(cells){const D=new Map(initial);for(const [d,t] of cells)for(const e of [d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]])D.set(e,t);return [...D];}
  for(let i=start;i<end;i++){
    let row=all[i];if(row.cells.length>1){let at=0;while(at<row.cells.length){
      const rest=row.cells.filter((_,j)=>j!==at),got=probe(A,signs(rest),1).witnesses[0];
      if(!got||got.reason!=='above-27'){at++;continue;}
      check(A,signs(rest),got);const shrink=extract(A,initial,[got],check)[0];
      if(!shrink||shrink.cells.length>=row.cells.length)throw Error('failed strict minimization');
      row=shrink;at=0;
    }}
    rows.push({index:i,before:all[i].cells.length,after:row.cells.length,...row});
  }
  return {start,end,source_rows:all.length,rows};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [bank,lo,hi,out]=process.argv.slice(2),c=prepare(),rows=JSON.parse(readFileSync(bank)).clauses,start=Number(lo),end=Number(hi);
 if(!out||!Number.isSafeInteger(start)||!Number.isSafeInteger(end)||start<0||end>rows.length||start>=end)throw Error('Expected BANK START END OUTPUT');
 const r=minimizeAmbientClauseBank(c.A,c.initial,rows,start,end,makeAmbientProbe,extractAmbientClauses,replayAmbientWitness,process.env.FULL_SEEDS==='1'?findAmbientObstruction:null);writeFileSync(out,JSON.stringify(r)+'\n');
}
