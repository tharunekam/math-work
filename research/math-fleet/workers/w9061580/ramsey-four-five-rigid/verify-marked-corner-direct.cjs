'use strict';
function directCorners() {
 const table=new Map, high=new Map;
 const pop=x=>{let n=0;while(x){x&=x-1;n++}return n};
 const indep5=(g,mask,k)=>{if(k===0)return true;while(pop(mask)>=k){const bit=mask&-mask,i=31-Math.clz32(bit);mask^=bit;if(indep5(g,mask&~g[i],k-1))return true}return false};
 let exactEdgeMasks=0;
 for(const jCount of [2,3]){
  const I=[2,3,4],J=Array.from({length:jCount},(_,i)=>5+i),H=Array.from({length:5-jCount},(_,i)=>5+jCount+i),unknown=[];
  for(let i=1;i<H.length;i++)for(let j=0;j<i;j++)unknown.push([H[i],H[j]]);
  for(const list of [I,J])for(const x of list)for(const h of H)unknown.push([x,h]);
  const knownBits=unknown.length;
  for(const x of I)for(const y of J)unknown.push([x,y]);
  const base=Array(10).fill(0),link=(g,x,y)=>{g[x]|=1<<y;g[y]|=1<<x};
  link(base,0,1);for(const x of I)link(base,0,x);for(const y of J)link(base,1,y);
  const remain=15-(1+I.length+J.length),end=2**unknown.length;
  for(let word=(1<<remain)-1;word<end;){
   const g=base.slice();let good=true;exactEdgeMasks++;
   for(let bits=word;bits;bits&=bits-1){const [x,y]=unknown[31-Math.clz32(bits&-bits)];if(g[x]&g[y]){good=false;break}link(g,x,y)}
   if(good&&g.every(m=>pop(m)<=4)&&!indep5(g,1023,5)){
    const key=jCount+':'+(word%2**knownBits),pattern=Math.floor(word/2**knownBits);
    if(!table.has(key))table.set(key,new Set);table.get(key).add(pattern);
    if(g.reduce((s,m)=>s+(pop(m)-3)**2,0)>=6){if(!high.has(key))high.set(key,new Set);high.get(key).add(pattern)}
   }
   const bit=word&-word,next=word+bit;word=next+Math.floor(((next^word)>>>2)/bit);
  }
 }
 return {table,high,exactEdgeMasks};
}
if(require.main===module){
 const {inputs,variance}=require('./verify-minimum-deficit.cjs'),{cornerIndex}=require('./verify-marked-corner.cjs');
 const [A]=inputs(),r=directCorners();
 function compare(reference,direct){if(reference.size!==direct.size)throw Error('key mismatch');let patterns=0;for(const [key,ms] of reference){const got=direct.get(key);if(!got||got.size!==ms.size||[...ms].some(x=>!got.has(x)))throw Error('pattern mismatch '+key);patterns+=ms.size}return{keys:reference.size,patterns}}
 console.log(JSON.stringify({exactEdgeMasks:r.exactEdgeMasks,full:compare(cornerIndex(A),r.table),high:compare(cornerIndex(A.filter(g=>variance(g)>=6)),r.high)}));
}
module.exports={directCorners};
