'use strict';

function insertGroup(gs,add){const members=new Set(add),skip=new Set();let hit=true;while(hit){hit=false;for(let i=0;i<gs.length;i++)if(!skip.has(i)){let n=0;for(let x of gs[i])if(members.has(x))n++;if(n>=2){for(let x of gs[i])members.add(x);if(members.size>6)return null;skip.add(i);hit=true;}}}return [...gs.filter((_,i)=>!skip.has(i)),[...members].sort((a,b)=>a-b)];}

function directionCandidates(shadow){
 const open=shadow.filter(r=>r.length<6),complete=shadow.filter(r=>r.length===6),blocked=new Uint8Array(67*67),owner=new Int16Array(67*67).fill(-1);
 for(const r of complete)for(let i=0;i<6;i++)for(let j=0;j<i;j++)blocked[67*r[i]+r[j]]=blocked[67*r[j]+r[i]]=1;
 for(let h=0;h<open.length;h++)for(let i=0;i<open[h].length;i++)for(let j=0;j<i;j++)owner[67*open[h][i]+open[h][j]]=owner[67*open[h][j]+open[h][i]]=h;
 const candidates=[],set=new Set(),byGroup=open.map(()=>[]);
 for(let h=0;h<open.length;h++){const init=open[h],others=Array.from({length:66},(_,i)=>i+1).filter(d=>!init.includes(d)&&init.every(v=>!blocked[67*d+v])),live=init.slice();
  function grow(pos){if(live.length===6){const full=live.slice().sort((a,b)=>a-b),k=full.join(',');if(set.has(k))return;const ids=new Set();for(let i=1;i<6;i++)for(let j=0;j<i;j++){let r=owner[67*full[i]+full[j]];if(r>=0)ids.add(r);}
    for(const r of ids)if(!open[r].every(x=>full.includes(x)))return;set.add(k);let id=candidates.length,cover=[...ids].sort((a,b)=>a-b);candidates.push(full);for(const g of cover)byGroup[g].push(id);return;}
   for(let i=pos;i+6-live.length<=others.length;i++){const x=others[i];if(live.every(v=>!blocked[67*x+v])){live.push(x);grow(i+1);live.pop();}}
  }grow(0);
 }return {open,complete,candidates,byGroup};
}

function spareBlocks(blocks){
 const adj=Array.from({length:67},()=>new Uint8Array(67).fill(1));for(const B of blocks)for(let j=0;j<B.length;j++)for(let i=0;i<j;i++)adj[B[i]][B[j]]=adj[B[j]][B[i]]=0;
 const ans=[],current=[];function grow(P){if(current.length===6){ans.push(current.slice());return;}for(let i=0;i+6-current.length<=P.length;i++){let x=P[i],Q=[];for(let j=i+1;j<P.length;j++)if(adj[x][P[j]])Q.push(P[j]);if(current.length+1+Q.length<6)continue;current.push(x);grow(Q);current.pop();}}
 grow(Array.from({length:66},(_,i)=>i+1));return ans;
}

function checkIntegerMultiple(pool, spare, packed, decode) {
  const cols=pool.candidates.concat(spare);
  if (packed.columns!==cols.length) throw Error('column count');
  const bytes=decode(packed.data);
  const sums=new Float64Array(4489),coefficients=[];
  let off=0, min=Infinity, max=0, nonzero=0, total=0;
  for (const B of cols) {
    let w=0, multiplier=1;
    for (;;) {
      if(off>=bytes.length || multiplier>2**28)throw Error('invalid unsigned integer encoding');
      const v=bytes[off++];w+=(v%128)*multiplier;
      if(v<128)break;
      multiplier*=128;
    }
    coefficients.push(w);min=Math.min(min,w);max=Math.max(max,w);total+=w;if(w)nonzero++;
    for(let j=1;j<6;j++)for(let i=0;i<j;i++)sums[67*B[j]+B[i]]+=w;
  }
  if(off!==bytes.length || !Number.isSafeInteger(total) || total!==107*packed.index)throw Error('total integer weight');
  for(const B of pool.complete)for(let j=1;j<6;j++)for(let i=0;i<j;i++)sums[67*B[j]+B[i]]+=packed.index;
  let equations=0;
  for(let b=2;b<=66;b++)for(let a=1;a<b;a++){if(sums[67*b+a]!==packed.index)throw Error('pair count at '+[a,b]);equations++;}
  return {index:packed.index,fixedMultiplicity:packed.index,additionalCandidateBlocks:cols.length,numberOfPositiveAdditionalCoefficients:nonzero,minimum: min,maximum:max,additionalTotalMultiplicity:total,allTotalMultiplicity:total+pool.complete.length*packed.index,exactPairEquations:equations};
}

const fs=require('node:fs');
const path=require('node:path');
const read=name=>JSON.parse(fs.readFileSync(path.join(__dirname,name),'utf8'));
const V=read('../witness.json');
let shadow=[];
for(const S of V.signedSections)for(const row of V.template){shadow=insertGroup(shadow,row.map(i=>Math.abs(S[i])));if(!shadow)throw Error('inconsistent section');}
for(const B of V.rootBlocks){shadow=insertGroup(shadow,B);if(!shadow)throw Error('inconsistent center block');}
const pool=directionCandidates(shadow),spare=spareBlocks(shadow);
if(pool.complete.length!==36||pool.candidates.length!==37097||spare.length!==57612)throw Error('enumeration');
const files=process.argv.slice(2);
for(const name of files.length?files:['strict-positive-300000.json'])console.log(JSON.stringify(checkIntegerMultiple(pool,spare,read(name),s=>Buffer.from(s,'base64')),null,2));
