'use strict';
const fs=require('node:fs'),path=require('node:path');
function survivors(bank,packets){
 const sets=bank.seven.map(()=>Array.from({length:128},()=>null));
 for(const packet of packets)for(const line of packet.trim().split(/\r?\n/)){
  const [r,mask,projection]=line.split('/').slice(0,3).map(s=>parseInt(s,36));
  const size=5**Array.from({length:7},(_,i)=>mask>>i&1).reduce((a,b)=>a+b,0);
  const table=sets[r][mask]??(sets[r][mask]=new Uint8Array(size));table[projection]=1;
 }
 return bank.seven.map((root,r)=>{
  const freq=Array(5).fill(0);for(const c of root.word)freq[+c]++;
  const groups=sets[r].map((table,mask)=>table?[Array.from({length:7},(_,i)=>i).filter(i=>mask>>i&1),table]:null).filter(Boolean);
  let lightNew=0,heavy=0,covered=0,rawKept=[];
  const expected=new Set(root.one.map(v=>parseInt(v)));
  for(let raw=0;raw<78125;raw++){
   let s=raw,cs=Array(7),f=freq.slice();for(let i=0;i<7;i++,s=Math.floor(s/5)){cs[i]=s%5;f[cs[i]]++;}
   const high=f.some(x=>x>13);if(high)heavy++;
   if(groups.some(([pins,table])=>table[pins.reduceRight((x,i)=>5*x+cs[i],0)])){
    if(expected.has(raw))throw Error('forbidden positive label');if(high)covered++;continue;
   }
   if(!high&&!expected.has(raw))lightNew++;
   rawKept.push(raw);
  }
  if(lightNew)throw Error('light coverage changed');return {r,heavy,covered,kept:rawKept};
 });
}
module.exports=survivors;
if(require.main===module){const packet=process.argv[2],bank=JSON.parse(fs.readFileSync(path.join(packet,'seven-anchor-word-banks.json'),'utf8'));
 const source=path.join(packet,'seven-star-direct'),raw=fs.readdirSync(source).filter(n=>n.endsWith('.pack')).map(n=>fs.readFileSync(path.join(source,n),'utf8'));
 const rows=survivors(bank,raw);if(process.argv[3])fs.writeFileSync(process.argv[3],JSON.stringify(rows));console.log(JSON.stringify(rows.map(v=>[v.r,v.heavy,v.covered,v.kept.length])));}
