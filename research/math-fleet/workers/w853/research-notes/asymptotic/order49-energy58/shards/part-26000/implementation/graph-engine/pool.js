'use strict';
function rank(records) {
 const seen=new Set(),out=[];const perm=[1,0,2,3];
 for(const x of records.slice().sort((a,b)=>b.num-a.num||a.L-b.L||a.idx-b.idx)){
  const p=perm[x.p],key=p+':'+x.sparse.join(',');if(seen.has(key))continue;seen.add(key);
  const f=Array.from({length:49},(_,j)=>j);for(let i=0;i<x.sparse.length;i+=2)f[x.sparse[i]]=x.sparse[i+1];if(f[0]!==0||new Set(f).size!==49||f.some(v=>!Number.isSafeInteger(v)||v<0||v>=49))throw Error('invalid reference permutation');out.push({f,p});
 }return out;
}
function chunk(model,records,start,end){return rank(records).slice(start,end).map(x=>{const z=model.plane(x.f,x.p);return {base:z.base,cost:z.cost};});}
function mask(n,L,words,planes){const lhs=256n*BigInt(n*n),rhs=BigInt(L)*1000000000n;const active=Array.from({length:words.length},(_,j)=>j);let live=active,proof=[];
 for(const [j,p] of planes.entries()){const largest=Math.max(...p.cost.map(row=>Math.max(...row.map(Math.abs))));if(!p.cost.every(a=>a.every(Number.isSafeInteger))||!Number.isSafeInteger(Math.abs(p.base)+n*largest))throw Error('unsafe tangent');const next=[];let least=null;
 for(const idx of live){const f=words[idx];let v=p.base;for(let k=0;k<f.length;k+=2)v+=p.cost[f[k]][f[k+1]];if(BigInt(v)*lhs<=rhs){next.push(idx);continue;}if(least===null||v<least)least=v;}
 proof.push([j,live.length-next.length,least]);live=next;
 } return {n,L,initial:active.length,pending:live,proof};
}
module.exports={rank,chunk,mask};