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

function validateLatticeWitness(pool,spare,w) {
 const assert=(p,msg)=>{if(!p)throw Error(msg);},key=B=>B.slice().sort((x,y)=>x-y).join(','),pairs=R=>R.flatMap((b,j)=>R.slice(0,j).map(a=>67*Math.max(a,b)+Math.min(a,b)));
 const all=pool.candidates.concat(spare),allowed=new Set(all.map(key)),freeBlocks=new Set(spare.map(key)),fixed=new Set(pool.complete.flatMap(pairs)),forced=new Set(pool.open.flatMap(pairs)),vs=Array.from({length:63},(_,i)=>i+4),F=new Set(spare.flatMap(pairs));
 assert(pool.complete.length===36&&fixed.size===540&&pool.open.length===87,'incorrect initial model');
 for(let b=2;b<=66;b++)for(let a=1;a<b;a++){const p=67*b+a;assert(Number(fixed.has(p))+Number(forced.has(p))+Number(F.has(p))===1,'unclassified pair');if(F.has(p))assert(a>=4,'free pair touching a fixed center');}
 const neighbors=(a,b)=>a!==b&&F.has(67*Math.max(a,b)+Math.min(a,b));
 assert(w.privateOwners.length===pool.open.length,'missing private owner');
 for(const [i,B] of w.privateOwners.entries()){
  assert(allowed.has(key(B))&&pool.open[i].every(t=>B.includes(t)),'invalid private owner');
  for(const [j,G] of pool.open.entries())assert(i===j||G.filter(t=>B.includes(t)).length<=1,'owner touches second forced group');
 }
 assert(freeBlocks.has(key(w.freeBlock)),'missing total correction');
 const reached=new Set([w.degreeRoot]);
 for(const [b,a,T] of w.degreeTransfers){
  assert(vs.includes(b)&&!reached.has(b)&&reached.has(a)&&T.length===5,'invalid degree tree');
  assert(freeBlocks.has(key([b,...T]))&&freeBlocks.has(key([a,...T])),'invalid degree move');reached.add(b);
 }
 assert(reached.size===63,'disconnected degree transfer');
 const active=new Set(vs);let cycleMoves=0;
 for(const {vertex:v,root,moves} of w.vertexEliminations){
  assert(active.has(v),'repeated pivot vertex');const N=[...active].filter(a=>neighbors(v,a)),covered=new Set();
  if(N.length){assert(N.includes(root),'invalid root neighbor');covered.add(root);}else assert(root===null,'nonempty root for isolated vertex');
  for(const [b,a,y,T] of moves){
   assert(N.includes(b)&&!covered.has(b)&&covered.has(a)&&active.has(y)&&new Set([a,b,v,y]).size===4&&T.length===4,'invalid neighbor tree');
   for(const [u,z] of [[v,b],[v,a],[y,b],[y,a]])assert(freeBlocks.has(key([u,z,...T])),'invalid four-cycle trade');
   covered.add(b);cycleMoves++;
  }
  assert(covered.size===N.length,'unreachable neighbor');active.delete(v);
 }
 assert(active.size<=3,'elimination left a possible nonzero balanced graph');
 const queue=[vs[0]],seen=new Set(queue);
 for(let i=0;i<queue.length;i++)for(const b of vs)if(!seen.has(b)&&neighbors(queue[i],b)){seen.add(b);queue.push(b);}
 assert(seen.size===63&&w.freeBlock.length>=3,'congruence independence requires connectivity and an odd cycle');
 const rank=F.size+pool.open.length;
 return {reducedPairCoordinates:rank,freePairCoordinates:F.size,independentForcedGroupCoordinates:pool.open.length,fixedPairs:fixed.size,verticesInFreeGraph:seen.size,privateOwnerBlocks:w.privateOwners.length,degreeTransferTreeEdges:w.degreeTransfers.length,vertexEliminations:w.vertexEliminations.length,certifiedFourCycleTransfers:cycleMoves,lastVertices:[...active],smithInvariantMultiplicities:{"1":rank-63,"5":62,"15":1},cokernelOrder:"3 * 5^63"};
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
console.log(JSON.stringify(validateLatticeWitness(pool,spare,read('lattice-witness.json')),null,2));
