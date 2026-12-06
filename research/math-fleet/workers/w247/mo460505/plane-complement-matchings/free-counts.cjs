#!/usr/bin/env node
'use strict';
const {models}=require('./models-and-word.json');
const id=Array.from({length:13},(_,i)=>i), receipts=[];
for(const lines of models){
  const t=id.map(a=>id.map(b=>a===b?a:-1));
  for(const r of lines)for(const a of r)for(const b of r)if(a!==b)t[a][b]=r.find(c=>c!==a&&c!==b);
  const source=[0,1,3];if(t[0][1]===3)throw Error('source triple is collinear');
  let tuples=0,automorphisms=0;
  for(const a of id)for(const b of id)for(const c of id){
    if(a===b||a===c||b===c||t[a][b]===c)continue;
    tuples++;const m=new Int8Array(13).fill(-1),inverse=new Int8Array(13).fill(-1),known=[],target=[a,b,c];
    function add(x,y){if(m[x]!==-1)return m[x]===y;if(inverse[y]!==-1)return false;m[x]=y;inverse[y]=x;known.push(x);return true;}
    for(let i=0;i<3;i++)add(source[i],target[i]);
    let ok=true;
    for(let i=0;i<known.length&&ok;i++)for(let j=0;j<i&&ok;j++){
      const u=known[i],v=known[j];
      ok=add(t[u][v],t[m[u]][m[v]]);
    }
    if(ok){if(known.length!==13||id.some(x=>id.some(y=>m[t[x][y]]!==t[m[x]][m[y]])))throw Error('map');automorphisms++;}
  }
  const free=Array.from({length:4},(_,i)=>{const k=i+1,N=13**k-13-26*(3**k-3);if(N%automorphisms)throw Error('orbit');return {k,affineOrder:3**(k-1),generatingTuples:N,independentCopies:N/automorphisms};});
  receipts.push({sourceTriple:source,orderedNoncollinearTriples:tuples,automorphisms,free});
}
console.log(JSON.stringify(receipts,null,2));
