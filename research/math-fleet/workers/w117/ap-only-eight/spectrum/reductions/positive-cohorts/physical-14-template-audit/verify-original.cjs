'use strict';
const fs=require('node:fs'), crypto=require('node:crypto');
function sourceTemplates(original, templates){
 const origMap=new Map(original.map((r,i)=>[r.join(','),i+1]));
 const canonical = r=>r.slice().sort((x,y)=>x-y);
 const rows=new Map();
 for(const [index,[width,red]] of templates.entries()){
  const blockers=[];
  for(let j=width-17;j<width;j++){
   let found=null;
   for(let i=0;i<red.length&&!found;i++)for(let k=i+1;k<red.length&&!found;k++){
    const tri=canonical([red[i],red[k],j]);
    if(tri[0]<tri[1]&&tri[1]<tri[2]&&2*tri[1]===tri[0]+tri[2])found=[red[i],red[k],j];
   }
   if(!found)throw Error('missing blocker in template '+index+' at '+j);
   blockers.push(found);
  }
  for(const sign of [1,-1])for(let step=1;step*(width-1)<278;step++)for(let start=0;start+step*(width-1)<278;start++){
    const cell=j=>start+step*(sign===1?j:width-1-j)+1, clause=canonical(red.map(cell)).map(x=>-x),key=clause.join(',');
    if(rows.has(key))continue;
    const hints=blockers.map(triple=>origMap.get(canonical(triple.map(cell)).map(x=>-x).join(',')));
    const last=canonical(Array.from({length:17},(_,j)=>cell(width-17+j)));
    hints.push(origMap.get(last.join(',')));
    if(hints.some(x=>!x))throw Error('unknown original AP row');
    rows.set(key,{clause,hints,template:index,sign,step,start});
  }
 }
 return [...rows.values()];
}
function checkPositive(db,clause,hints){const f=new Set(clause.map(x=>-x));for(let i=0;i<hints.length;i++){const c=db[hints[i]-1];if(!c)throw Error('unavailable antecedent');const a=[];for(const x of c){if(f.has(x))throw Error('satisfied antecedent');if(!f.has(-x))a.push(x)}if(a.length===1)f.add(a[0]);else if(a.length===0&&i===hints.length-1)return true;else throw Error('non-unit antecedent '+hints[i])}throw Error('missing conflict')}
const [input,expected,output]=process.argv.slice(2);
const buf=fs.readFileSync(input), meta=JSON.parse(fs.readFileSync(expected));
const hash=x=>crypto.createHash('sha256').update(x).digest('hex');
if(hash(buf)!==meta.original_sha256)throw Error('wrong canonical formula');
const db=buf.toString().split(/\r?\n/).filter(x=>/^-?\d/.test(x)).map(s=>s.trim().split(/\s+/).map(Number).slice(0,-1));
const certificates=sourceTemplates(db,meta.templates);
for(const a of certificates)checkPositive(db,a.clause,a.hints);
const lines=certificates.map((r,i)=>[db.length+i+1,...r.clause,0,...r.hints,0].join(' ')).join('\n')+'\n';
if(hash(lines)!==meta.sha256||lines.length!==meta.bytes)throw Error('proof digest mismatch');
fs.writeFileSync(output,lines);
console.log(JSON.stringify({verified:certificates.length,hints:certificates.reduce((a,x)=>a+x.hints.length,0),sha256:hash(lines)}));
