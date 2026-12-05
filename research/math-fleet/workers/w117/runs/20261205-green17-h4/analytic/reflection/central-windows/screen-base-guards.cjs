'use strict';
const fs=require('node:fs'),crypto=require('node:crypto');
function originalRows(){let rs=[];for(let d=1;d<=138;d++)for(let a=0;a+2*d<278;a++)rs.push([-(1+a),-(1+a+d),-(1+a+2*d)]);for(let d=1;d<=17;d++)for(let a=0;a+16*d<278;a++)rs.push(Array.from({length:17},(_,j)=>1+a+j*d));for(let d=1;d<=139;d++)rs.push([-(279-2*d),-(279-d)]);rs.push([-278],[-277],Array.from({length:15},(_,k)=>262+k));return rs}

function closures(rows, cubes) {
  const watches=Array.from({length:557},()=>[]);
  const positions=[],values=new Int8Array(279),trail=[];
  let head=0;
  function value(lit) {return Math.sign(lit)*values[Math.abs(lit)];}
  function put(lit) {
    const previous=value(lit);
    if(previous!==0)return previous>0;
    values[Math.abs(lit)]=Math.sign(lit);trail.push(lit);return true;
  }
  for(let i=0;i<rows.length;i++){
    const row=rows[i];positions.push([0,1]);
    if(row.length===1){if(!put(row[0]))throw Error('conflicting original units');}
    else {watches[278+row[0]].push(i);watches[278+row[1]].push(i);}
  }
  function propagate() {
    while(head<trail.length) {
      const falseLit=-trail[head++],affected=watches[278+falseLit];let j=0;
      while(j<affected.length){
        const id=affected[j],clause=rows[id],w=positions[id];
        const slot=clause[w[0]]===falseLit?0:1;
        if(clause[w[slot]]!==falseLit)throw Error('invalid watcher');
        const otherIndex=w[slot^1],other=clause[otherIndex];
        if(value(other)>0){j++;continue;}
        let replacement=-1;
        for(let k=0;k<clause.length;k++)if(k!==otherIndex&&value(clause[k])>=0){replacement=k;break;}
        if(replacement>=0){
          w[slot]=replacement;affected[j]=affected.at(-1);affected.pop();
          watches[278+clause[replacement]].push(id);
        }else {if(!put(other))return false;j++;}
      }
    }
    return true;
  }
  if(!propagate())throw Error('root contradiction');
  const root=trail.length;
  const result=[];
  for(const guard of cubes){
    let ok=true;
    for(const l of guard)if(!put(l))ok=false;
    result.push(ok&&propagate()?trail.slice().sort((a,b)=>Math.abs(a)-Math.abs(b)):null);
    while(trail.length>root)values[Math.abs(trail.pop())]=0;
    head=root;
  }
  return result;
}

function screen(t,guards,cohort,closures,originalRows){const raw=originalRows(),closed=closures(raw,guards),bits=Array.from({length:278},(_,i)=>1n<<BigInt(i)),inside=bits.reduce((m,b,i)=>t<=i&&i<=277-t?m|b:m,0n),rows=[];for(let d=1;16*d<278;d++)for(let a=0;a+16*d<278;a++){const ws=Array.from({length:17},(_,j)=>a+j*d),mask=ws.reduce((m,i)=>m|bits[i],0n);rows.push([mask,mask&~inside,mask&inside])}
 const cert=closed.map((signed,idx)=>{if(!signed)return null;let red=0n,both=0n,possible=0n;const s=new Set(signed);for(let i=0;i<278;i++){if(s.has(i+1))red|=bits[i];if(s.has(i+1)&&s.has(278-i))both|=bits[i];if(!s.has(-(i+1))&&!s.has(278-i))possible|=bits[i]}let count=0,minOutside=17;for(const [m,out,ins] of rows){if(red&out||both&ins||!(ins&possible))continue;count++;if(m===ins)minOutside=0;else if(minOutside>0){let r=out,n=0;while(r){r&=r-1n;n++}minOutside=Math.min(n,minOutside)}}return {idx,candidates:count,minOutside}});
 const sum=ids=>{const base=ids.map(i=>cert[i]).filter(q=>q!==null),least=base.reduce((a,b)=>a.candidates<b.candidates?a:b);return {cases:ids.length,originalBCPConflicts:ids.length-base.length,additionalContradictions:base.filter(r=>!r.candidates).length,remainingCandidates:base.reduce((a,b)=>a+b.candidates,0),minimum:least,maximum:Math.max(...base.map(q=>q.candidates))}};return {t,all:sum(guards.map((_,i)=>i)),cohort:sum(cohort),countRows:rows.length,certificate:cert}}
const bytes=fs.readFileSync(process.argv[2]);if(crypto.createHash('sha256').update(bytes).digest('hex')!=='31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612')throw Error('invalid frozen roster');const ids=JSON.parse(fs.readFileSync(process.argv[3])).source_unresolved_ids,results=screen(96,JSON.parse(bytes),ids,closures,originalRows);const baseline=JSON.parse(fs.readFileSync(__dirname+'/historical-gap96.json'));for(const [actual,expected]of [[results.all,baseline.all],[results.cohort,baseline.unresolved469]]){if(JSON.stringify(actual)!==JSON.stringify(expected))throw Error('snapshot mismatch');console.log(JSON.stringify(actual))}
