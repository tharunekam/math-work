#!/usr/bin/env node
// Arguments are the original formula, the original 44-clause LRAT replay, and an output directory.
'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const sha=b=>crypto.createHash('sha256').update(b).digest('hex');
function transferProofs(rows,proofText){
 const key=c=>c.slice().sort((a,b)=>a-b).join(','),known=new Map(rows.map((c,i)=>[key(c),i+1])),transformed=new Map(),counts={},sourceOrigins=[],gcd=(a,b)=>b?gcd(b,a%b):a;
 const verify=(c,h)=>{const base=new Set(c.map(x=>-x));for(let j=0;j<h.length;j++){const row=rows[h[j]-1];if(row.some(x=>base.has(x)))throw Error('satisfied');const left=row.filter(x=>!base.has(-x));if(j+1===h.length){if(left.length)throw Error('open end')}else{if(left.length!==1)throw Error('nonunit');base.add(left[0])}}};
 for(const line of proofText.trim().split('\n')){
  const y=line.trim().split(/\s+/).map(Number),pos=y.indexOf(0),c=y.slice(1,pos),hints=y.slice(pos+1,-1),deps=hints.map(id=>rows[id-1]);verify(c,hints);
  const positions=[...new Set([...c,...deps.flat()].map(Math.abs))].sort((a,b)=>a-b),lo=positions[0],dist=positions[positions.length-1]-lo,div=positions.slice(1).reduce((a,b)=>gcd(a,b-lo),0),width=dist/div;
  let legal=0,whole=0,shiftOnly=0;
  for(let d=1;d*width<=277;d++)for(const slope of [d,-d])for(let start=slope>0?1:1+d*width;start<=(slope>0?278-d*width:278);start++){
    const f=x=>Math.sign(x)*(start+slope*((Math.abs(x)-lo)/div));const tuple=deps.map(row=>known.get(key(row.map(f))));if(tuple.some(x=>!x))continue;
    const clause=c.map(f);if(new Set(clause).size!==c.length)throw Error('not injective');verify(clause,tuple);legal++;if(slope===div)shiftOnly++;if(known.has(key(clause))){whole++;continue}
    const candidate={c:clause,h:tuple,origin:y[0],source_min:lo,source_divisor:div,target_start:start,step:slope};
    const k=key(clause),old=transformed.get(k);if(!old||tuple.length<old.h.length)transformed.set(k,candidate)
  }
  counts[y[0]]=legal;sourceOrigins.push({id:y[0],support_min:lo,support_max:lo+dist,common_stride:div,legal_maps:legal,positive_unit_slope_maps:shiftOnly,existing_rows:whole});
 }
 const candidates=[...transformed.values()].sort((a,b)=>a.c.length-b.c.length||(key(a.c)<key(b.c)?-1:key(a.c)>key(b.c)?1:0));
 const minimal=[],individual=[];let subOriginal=0,subNew=0;
 for(const entry of candidates){const members=new Set(entry.c);
  if(rows.some(r=>r.length<=members.size&&r.every(v=>members.has(v)))){subOriginal++;continue}
  individual.push(entry);
  if(minimal.some(e=>e.c.every(v=>members.has(v)))){subNew++;continue}
  minimal.push(entry)
 }
 return {sources:sourceOrigins,maps:Object.values(counts).reduce((a,b)=>a+b,0),unique_transformed:candidates.length,subsumed_by_original:subOriginal,subsumed_by_transformed:subNew,minimal}
}
function checkExport(rows,cnf,lrat){
 const cuts=cnf.trimEnd().split('\n').slice(1).map(x=>x.trim().split(/\s+/).map(Number));const lines=lrat.trimEnd().split('\n');if(cuts.length!==lines.length)throw Error('count');let hints=0;
 for(let i=0;i<lines.length;i++){const z=lines[i].split(/\s+/).map(Number),ending=z.indexOf(0);if(z[0]!==21603+i||z[z.length-1]!==0||cuts[i].at(-1)!==0||JSON.stringify(z.slice(1,ending))!==JSON.stringify(cuts[i].slice(0,-1)))throw Error('binding');const g=new Set(z.slice(1,ending).map(x=>-x));for(let k=ending+1;k+1<z.length;k++){const id=z[k];if(id<1||id>21602)throw Error('non-source hint');const r=rows[id-1];if(r.some(v=>g.has(v)))throw Error('satisfied row');const available=r.filter(v=>!g.has(-v));if(k+2===z.length){if(available.length!==0)throw Error('no literal conflict')}else{if(available.length!==1)throw Error('nonunit');g.add(available[0])}hints++}}
 return {verified:true,clauses:cuts.length,hints}
}
const [f,l,out]=process.argv.slice(2);const formula=fs.readFileSync(f,'ascii'),proof=fs.readFileSync(l,'ascii');if(sha(formula)!=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'||sha(proof)!=='12884b0c65047149a211892b4d8c099238497e63e48cb4f4fcb8da539f1a2819')throw Error('wrong inputs');
const rows=formula.trimEnd().split('\n').slice(1).map(l=>l.trim().split(/\s+/).map(Number).slice(0,-1));const t=transferProofs(rows,proof);const newCNF='p cnf 278 '+t.minimal.length+'\n'+t.minimal.map(z=>z.c.join(' ')+' 0\n').join('');const newLRAT=t.minimal.map((z,i)=>[21603+i,...z.c,0,...z.h,0].join(' ')+'\n').join('');const augmented='p cnf 278 '+(21602+t.minimal.length)+'\n'+formula.slice(formula.indexOf('\n')+1)+newCNF.slice(newCNF.indexOf('\n')+1);
const replay=checkExport(rows,newCNF,newLRAT);if(replay.clauses!==5275||replay.hints!==90525||sha(newCNF)!=='2a220f2daa7125988a3b8f01cd4d84a5c8a318207519ec1ac22e2b8573a5ea9e'||sha(newLRAT)!=='d5031d19d277467664d511b85d4fef2d93bc120a8ff04d43d8e5ae60e9beb551'||sha(augmented)!=='56b68ce6f16dbda6b0269136bd16c9237bca33400eaf2ccb03f16c146999f972')throw Error('regenerated proof mismatch');
fs.mkdirSync(out,{recursive:true});for(const [name,body] of [['derived5275.cnf',newCNF],['derived5275.lrat',newLRAT],['augmented26877.cnf',augmented]])fs.writeFileSync(path.join(out,name),body);console.log(JSON.stringify(replay));
