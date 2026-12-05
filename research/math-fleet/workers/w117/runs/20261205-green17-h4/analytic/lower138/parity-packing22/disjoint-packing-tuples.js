#!/usr/bin/env node
'use strict';
function packedTuples(n,p){const blocked=new Set([0,1,2,17,18,19,34,35,36,102,103,104,119,120,121,136,137,138]),cells=Array.from({length:n},(_,i)=>i).filter(i=>!blocked.has(p+i*2));const rr=[];for(let d=1;16*d<n;d++)for(let a=0;a+16*d<n;a++){const xs=Array.from({length:17},(_,j)=>a+j*d).filter(i=>!blocked.has(p+i*2));rr.push({a,d,mask:xs.reduce((z,i)=>z|(1n<<BigInt(i)),0n)})}const certs=[null,null,new Map(),new Map(),new Map(),new Map()];const lengths=Array(7).fill(0);const ids=[];function rec(start,used){let k=ids.length;lengths[k]++;if(k>=3){const t=6-k;if(t>=1&&t<=3){const room=cells.filter(i=>(used&(1n<<BigInt(i)))===0n);function sub(at,pos,carry){if(pos===t){let idx=carry.reduce((x,y)=>x*71+y+1,0);if(!certs[k].has(idx))certs[k].set(idx,{cells:carry,rows:ids.slice()});return}for(let j=at;j<=room.length-(t-pos);j++)sub(j+1,pos+1,[...carry,room[j]])}sub(0,0,[])}}if(k===5)return;for(let j=start;j<rr.length;j++)if(!(used&rr[j].mask)){ids.push(j);rec(j+1,used|rr[j].mask);ids.pop()}}rec(0,0n);return{n,p,rows:rr.map(({a,d})=>[a,d]),lengths,tuples:[...certs[5].values(),...certs[4].values(),...certs[3].values()]}}
for(let parity=0;parity<2;parity++){
 const table=packedTuples(70-parity,parity);
 const redPair=table.tuples.filter(t=>t.cells.length===2);
 const redTriples=table.tuples.filter(t=>t.cells.length===3);
 if(redPair.length!==(parity?0:1)||redTriples.length!==(parity?17864:17260))throw Error('coverage mismatch');
 for(const t of table.tuples){
   if(t.cells.length+t.rows.length!==6)throw Error('six required');
   const avoid=new Set(t.cells),occupied=new Set(),holes=new Set([0,1,2,17,18,19,34,35,36,102,103,104,119,120,121,136,137,138]);
   for(const r of t.rows){const [a,d]=table.rows[r];for(let j=0;j<17;j++){const x=a+d*j;if(holes.has(parity+2*x))continue;if(avoid.has(x)||occupied.has(x))throw Error('non-disjoint or failed avoidance');occupied.add(x)}}
 }
 console.log(JSON.stringify({parity,pairs:redPair,triples:redTriples.length,disjointTupleCounts:table.lengths}));
}
