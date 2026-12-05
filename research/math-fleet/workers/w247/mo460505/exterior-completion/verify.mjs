import fs from 'node:fs';
import assert from 'node:assert/strict';
const witnesses=JSON.parse(fs.readFileSync(new URL('witnesses.json',import.meta.url),'utf8'));
const points=Array.from({length:66},(_,i)=>i+1);
function minimumCapacityDeletions(old, quotas, budget) {
  const covers=new Set();
  function visit(dropped) {
    if(dropped.size>budget)return;
    const violations=quotas.map(({x,target})=>({target,present:old.flatMap((b,i)=>b.includes(x)&&!dropped.has(i)?[i]:[])}))
      .filter(h=>h.present.length>h.target).sort((a,b)=>a.present.length-b.present.length);
    if(!violations.length){covers.add([...dropped].sort((a,b)=>a-b).join(','));return;}
    for(const i of violations[0].present){dropped.add(i);visit(dropped);dropped.delete(i);}
  }
  visit(new Set());
  return [...covers].map(x=>x.split(',').map(Number));
}
function sevenCanComplete(w, dropped, quotas) {
  const kept=w.original_exterior_blocks.filter((_,i)=>!dropped.includes(i));
  const taken=new Uint8Array(67*67), missing=Array(67).fill(0);
  for(const r of w.retained_secants.concat(kept))for(const a of r)for(const b of r)if(a!==b)taken[67*a+b]=1;
  for(const {x,target} of quotas)missing[x]=target-kept.filter(r=>r.includes(x)).length;
  const active=points.filter(x=>missing[x]>0),opts=[],col=Array.from({length:67},()=>[]),bits=[];
  function candidates(r,rem) {
    if(r.length===6){const i=opts.length;opts.push(r);bits.push(r.reduce((m,x)=>m|1n<<BigInt(x),0n));for(const x of r)col[x].push(i);return;}
    for(let i=0;i+6-r.length<=rem.length;i++){const a=rem[i];candidates(r.concat(a),rem.slice(i+1).filter(b=>!taken[67*a+b]));}
  }
  candidates([],active);
  const start=active.reduce((m,x)=>m|1n<<BigInt(x),0n),selection=[];
  function search(left){
    if(!left)return true;
    let best=null;
    for(const a of active)if(missing[a]){
      const fits=col[a].filter(i=>{
        if((bits[i]&left)!==bits[i])return false;
        return selection.every(j=>{const m=bits[i]&bits[j];return (m&(m-1n))===0n;});
      });
      if(fits.length<missing[a])return false;
      if(best===null||fits.length<best.length)best=fits;
    }
    for(const i of best){let next=left;for(const x of opts[i])if(--missing[x]===0)next^=1n<<BigInt(x);
      selection.push(i);if(search(next))return true;selection.pop();for(const x of opts[i])missing[x]++;}
    return false;
  }
  return search(start);
}
for(const w of witnesses){
  const s=new Set(w.section),sec=w.retained_secants,ex=w.complete_exterior_blocks,old=w.original_exterior_blocks;
  assert.equal(sec.length,26);assert.equal(ex.length,26);assert.equal(old.length,28);
  assert(sec.every(r=>r.filter(x=>s.has(x)).length===3));assert(ex.every(r=>r.every(x=>!s.has(x))));
  const allPairs=new Set();for(const r of sec.concat(ex))for(let i=0;i<6;i++)for(let j=0;j<i;j++){
    const pair=[r[i],r[j]].sort((a,b)=>a-b).join(',');assert(!allPairs.has(pair));allPairs.add(pair);
  }
  for(const x of s)for(const y of s)if(x<y)assert(allPairs.has([x,y].join(',')));
  const quotas=points.filter(x=>!s.has(x)).map(x=>({x,target:2*sec.filter(b=>b.includes(x)).length}));
  for(const {x,target} of quotas)assert.equal(ex.filter(b=>b.includes(x)).length,target);
  const canonical=r=>r.slice().sort((a,b)=>a-b).join(',');const before=new Set(old.map(canonical));
  assert.equal(ex.filter(r=>before.has(canonical(r))).length,20);
  assert.deepEqual(minimumCapacityDeletions(old,quotas,6),[]);
  const seven=minimumCapacityDeletions(old,quotas,7);assert.equal(seven.length,13);
  for(const cut of seven){assert.equal(cut.length,7);assert.equal(sevenCanComplete(w,cut,quotas),false);}
  console.log('Design '+w.source_design+': minimum eight original exterior blocks changed; 26 secants and 26 exterior blocks assigned.');
}
