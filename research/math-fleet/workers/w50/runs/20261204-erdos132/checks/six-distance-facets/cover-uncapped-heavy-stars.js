'use strict';
const fs=require('node:fs'),path=require('node:path');
function compress(bank,packets){
 const rules=bank.seven.map(()=>[]),digits=[1,5,25,125,625,3125,15625];
 for(const packet of packets)for(const line of packet.trim().split(/\r?\n/)){
  const [r,m,v,id,sites,hues]=line.split('/').map(s=>parseInt(s,36));rules[r].push([m,v,id,sites,hues]);
 }
 return bank.seven.map((q,r)=>{
  const f=Array(5).fill(0);for(const c of q.word)f[+c]++;
  const heavy=new Uint8Array(78125);let count=0;for(let s=0;s<78125;s++){
   let w=s,c=f.slice();for(let j=0;j<7;j++,w=Math.floor(w/5))c[w%5]++;
   if(c.some(x=>x>=14)){heavy[s]=1;count++;}
  }
  const rows=[],by=Array.from({length:78125},()=>null),uncovered=heavy.slice();
  for(const record of rules[r]){
   const [mask,tail]=record;let v=tail,base=0,free=[];
   for(let i=0;i<7;i++)if((mask>>i)&1){base+=(v%5)*digits[i];v=Math.floor(v/5);}else free.push(digits[i]);
   if(v!==0)throw Error('partial word exceeds mask');const candidates=[];
   function visit(j,s){if(j===free.length){if(heavy[s])candidates.push(s);return;}for(let h=0;h<5;h++)visit(j+1,s+h*free[j]);}
   visit(0,base);if(candidates.length){
    const id=rows.length;for(const s of candidates)(by[s]??(by[s]=[])).push(id);rows.push({record,candidates,score:candidates.length});
   }
  }
  const max=Math.max(0,...rows.map(x=>x.score));let bins=Array.from({length:max+1},()=>[]);rows.forEach((row,i)=>bins[row.score].push(i));
  const used=[];for(let at=max;at>0;at--)while(bins[at].length){
   const id=bins[at].pop(),row=rows[id];if(row.score!==at)continue;
   used.push(row.record);for(const s of row.candidates)if(uncovered[s]){
    uncovered[s]=0;for(const j of by[s]){const h=--rows[j].score;if(h>0)bins[h].push(j);}
   }
  }
  return {r,heavy:count,needed:used.length,patterns:used,fresh:Array.from({length:78125},(_,i)=>i).filter(i=>uncovered[i])};
 });
}
module.exports=compress;
if(require.main===module){const p=process.argv[2],bank=JSON.parse(fs.readFileSync(path.join(p,'seven-anchor-word-banks.json'),'utf8')),dir=path.join(p,'seven-star-direct');
 const rows=compress(bank,fs.readdirSync(dir).filter(x=>x.endsWith('.pack')).map(x=>fs.readFileSync(path.join(dir,x),'utf8')));
 fs.writeFileSync(process.argv[3],JSON.stringify(rows));console.log(JSON.stringify(rows.map(x=>[x.heavy,x.needed,x.fresh.length])));}
