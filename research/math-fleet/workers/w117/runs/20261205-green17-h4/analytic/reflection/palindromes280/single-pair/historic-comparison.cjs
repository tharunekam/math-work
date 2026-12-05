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

function graph(){const b=Array.from({length:278},(_,i)=>1n<<BigInt(i)),g=b.map(()=>0n);for(let d=1;16*d<278;d++)for(let a=0;a+16*d<278;a++){const xs=Array.from({length:17},(_,j)=>a+j*d),r=xs.reduce((m,x)=>m|b[277-x],0n);for(const x of xs)g[x]|=r^b[277-x]}return g}
const b=fs.readFileSync(process.argv[2]);if(crypto.createHash('sha256').update(b).digest('hex')!=='31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612')throw Error('unrecognized canonical roster');const roster=JSON.parse(b),cohort=JSON.parse(fs.readFileSync(process.argv[3])).source_unresolved_ids,g=graph(),flags=closures(originalRows(),roster).map(q=>{if(!q)return null;const s=new Set(q),actual=[],possible=[];let capacity=0;for(let u=0;u<278;u++){let x=u+1,y=278-u;if(s.has(x)&&s.has(-y))actual.push(u);if(!s.has(-x)&&!s.has(y))possible.push(u);if(u<139&&!((s.has(x)&&s.has(y))||(s.has(-x)&&s.has(-y))))capacity++}const edges=v=>v.some(i=>v.some(j=>!!(g[i]&(1n<<BigInt(j)))));return {known:actual.length,capacity,knownEdge:edges(actual),possibleEdge:edges(possible)}});
function report(ids){const items=ids.map(i=>flags[i]).filter(Boolean),hist={};for(const r of items)hist[r.known]=(hist[r.known]||0)+1;return{cases:ids.length,sourceImmediateConflicts:ids.length-items.length,alreadyTwoMismatches:items.filter(r=>r.known>=2).length,alreadyRedOnlyEdge:items.filter(r=>r.knownEdge).length,zeroPossibleRedOnlyEdge:items.filter(r=>!r.possibleEdge).length,maximumOnePossibleMismatch:items.filter(r=>r.capacity<=1).length,minimumPossibleMismatchPairs:Math.min(...items.map(r=>r.capacity)),maximumForcedMismatchPairs:Math.max(...items.map(r=>r.known)),forcedMismatchHistogram:hist}}
const ref=JSON.parse(fs.readFileSync(__dirname+'/historical-guards.json'));for(const [key,ids] of [['all',roster.map((_,i)=>i)],['unresolved',cohort]]){const result=report(ids);if(JSON.stringify(result)!==JSON.stringify(ref[key]))throw Error('snapshot mismatch '+key);console.log(key,JSON.stringify(result))}
