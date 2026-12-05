'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const {closures}=require(process.argv[2]);
const [formula,roster,ledger,basisFile,out]=process.argv.slice(3);
const hf=b=>crypto.createHash('sha256').update(b).digest('hex');
const fb=fs.readFileSync(formula),rb=fs.readFileSync(roster),root=JSON.parse(rb),known=JSON.parse(fs.readFileSync(ledger)),basis=JSON.parse(fs.readFileSync(basisFile));
if(hf(fb)!=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'||hf(rb)!=='31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612')throw Error('source');
const db=fb.toString().trimEnd().split('\n').slice(1).map(l=>l.trim().split(/\s+/).map(Number).slice(0,-1)),extra=basis.map(v=>v.guard.map(x=>-x)),all=db.concat(extra),covered=new Set(known.ids);
const base=closures(db,root),aug=closures(all,root);
const newIds=aug.flatMap((x,i)=>!covered.has(i)&&x===null?[i]:[]),newUnits=aug.flatMap((x,i)=>!covered.has(i)&&x&&base[i]&&x.length>base[i].length?[{id:i,units:x.filter(v=>!base[i].includes(v))}]:[]);
function trace(id,required){
  const facts=new Set(root[id]),hints=[];
  for(;;){
    const prior=facts.size;
    for(let i=0;i<all.length;i++){
      const row=all[i];let sat=false,unknown=0,last=0;
      for(const lit of row){if(facts.has(lit)){sat=true;break;}if(!facts.has(-lit)){unknown++;last=lit;if(unknown>1)break;}}
      if(sat||unknown>1)continue;
      if(unknown===0){if(required)throw Error('unexpected contradiction');hints.push(i+1);return hints;}
      facts.add(last);hints.push(i+1);
      if(required&&required.every(x=>facts.has(x)))return hints;
    }
    if(facts.size===prior)throw Error('failed transfer '+id);
  }
}
function replay(id,required,hints){
  const facts=new Set(root[id]);for(let j=0;j<hints.length;j++){
    const row=all[hints[j]-1];if(row.some(x=>facts.has(x)))throw Error('satisfied hint');
    const live=row.filter(x=>!facts.has(-x));if(live.length===1)facts.add(live[0]);
    else if(live.length===0&&!required&&j===hints.length-1)return;
    else throw Error('bad positive hint');
  }
  if(!required||!required.every(x=>facts.has(x)))throw Error('unproven units');
}
const exclusions=newIds.map(id=>{const hints=trace(id,null);replay(id,null,hints);return{id,hints};});
const unitProofs=newUnits.map(row=>{const hints=trace(row.id,row.units);replay(row.id,row.units,hints);return{...row,hints};});
const result={original_sha256:hf(fb),roster_sha256:hf(rb),basis,previous_count:covered.size,newly_closed:newIds,closed_source_hints:exclusions,forced_on_open_guards:unitProofs};
fs.writeFileSync(out,JSON.stringify(result,null,1)+'\n');console.log(covered.size,newIds.length,newIds.join(','),newUnits.length,newUnits.reduce((n,x)=>n+x.units.length,0));

