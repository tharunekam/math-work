'use strict';
const assert=require('node:assert/strict');
const {partitionsAtRay,localMaxima}=require('./fifteen-point-extremum.cjs');

function rejectReason(lines){
 const n=16, degree=Array(n).fill(0);
 for(const L of lines)for(const v of L)++degree[v];
 if(Math.max(...degree)>6)return 'degree';
 const product=Array.from({length:n},()=>new Uint16Array(n));
 for(const [a,b,c] of lines){
   assert.ok(!product[a][b]&&!product[a][c]&&!product[b][c]);
   product[a][b]=product[b][a]=1<<c;
   product[a][c]=product[c][a]=1<<b;
   product[b][c]=product[c][b]=1<<a;
 }
 // A line and any marked point outside it must lie in one 13-point plane.
 // Every time a known pair is internal, its marked third point is mandatory.
 for(const L of lines){
   const lineMask=L.reduce((s,x)=>s|(1<<x),0);
   for(let x=0;x<n;x++)if(!(lineMask&1<<x)){
     let seen=0,pending=lineMask|1<<x,count=0;
     while(pending){
       const bit=pending&-pending,i=31-Math.clz32(bit);pending^=bit;
       if(++count>8)return 'nineInOnePlane';
       for(let j=seen;j;j&=j-1)pending|=product[i][31-Math.clz32(j&-j)]&~(seen|bit);
       seen|=bit;
     }
   }
 }
 return 'survives';
}

function rootedCandidates(kind,visit){
 const base=Array.from({length:6},(_,i)=>[0,1+2*i,2+2*i]),v=(i,b)=>1+2*i+b;
 let triples,edges,extras=[];
 if(kind===2){
   triples=[[0,4,5],[1,3,5],[2,3,4]];
   edges=[[0,1,2],[0,2,1],[1,2,0],[0,3,0],[1,4,1],[2,5,2]];
   extras=[[3,1,2],[4,0,2],[5,0,1]];
 }else{
   triples=[[0,1,2],[3,4,5]];edges=[];
   for(let i=0;i<3;i++)for(let j=0;j<3;j++)edges.push([i,3+j,(i+j)%3]);
 }
 // Swapping the two ends of each full ray changes the relative signs on incident pair blocks.
 // Normalize the signs along a spanning tree of saturated pair blocks.
 const parent=[0,1,2,3,4,5],root=i=>{while(i!==parent[i])i=parent[i];return i;},tree=[];
 for(let k=0;k<edges.length;k++){if(kind===1&&k===0)continue;const [i,j]=edges[k];if(root(i)!==root(j)){tree.push(k);parent[root(i)]=root(j);}}
 if(tree.length!==5)throw Error('gauge');
 const jobs=[];
 for(const [j,[a,b,c]]of edges.entries()){
  if(kind===1&&j===0){jobs.push([0,1,2,3].map(k=>[[v(a,k%2),v(b,k>>1),13+c]]));continue;}
  const bits=tree.includes(j)?[0]:[0,1];jobs.push(bits.map(t=>[[v(a,0),v(b,t),13+c],[v(a,1),v(b,1^t),13+c]]));
 }
 for(const [j,F]of triples.entries()){
  const ts=Array.from({length:8},(_,u)=>F.map((i,k)=>v(i,u>>k&1)));
  if(kind===0&&j===0)jobs.push(ts.map(l=>[l]));
  else{const pairs=[];for(let p=0;p<8;p++)for(let q=0;q<p;q++)if(ts[p].filter(x=>ts[q].includes(x)).length<=1)pairs.push([ts[p],ts[q]]);
   jobs.push(pairs);}
 }
 for(const [i,a,b]of extras)jobs.push([0,1].map(t=>[[v(i,t),13+a,13+b]]));
 let count=0;
 function go(k,ls){if(k===jobs.length){count++;visit(ls);return;}for(const option of jobs[k])go(k+1,[...ls,...option]);}
 go(0,base);return count;
}
function verify(){
 const g=localMaxima(),six=partitionsAtRay(6,g,16),seven=partitionsAtRay(7,g,16);
 assert.deepEqual([six.value,seven.value],[23,16]);
 const high=Object.fromEntries(Object.entries(six.options).filter(([,v])=>v>=21));
 assert.deepEqual(high,{'1.1,1.1,1.1,2.0':23,'1.0,1.0,1.1,1.1,1.1':21,
    '0.1,1.0,1.1,1.1,2.0':21,'0.2,1.1,2.0,2.0':21});
 const totals=[];
 for(const k of [0,1,2,3]){
   const reasons={};
   const total=rootedCandidates(k,lines=>{
     assert.equal(lines.length,k===3?28:27);
     const why=rejectReason(lines);
     reasons[why]=1+(reasons[why]||0);
   });
   totals.push({total,reasons});
 }
 assert.deepEqual(totals,[{total:2048,reasons:{nineInOnePlane:2048}},
   {total:8192,reasons:{nineInOnePlane:8192}},
   {total:65536,reasons:{degree:3072,nineInOnePlane:62464}},
   {total:4096,reasons:{nineInOnePlane:4096}}]);
 return {rayCategories:six.categories,rayStates:six.states,firstPartitions:high,totals,
   maximumSixteenPointLines:29,upperWithoutCompletePlane:26};
}
if(require.main===module)console.log(JSON.stringify(verify(),null,2));
module.exports={verify};
