'use strict';
function enumerate(n,k,mandatory=[],prohibited=[],firstOnly=false){const blue=new Set(prohibited),members=Array.from({length:n},()=>[]),end=[],pending=new Int32Array(n);
for(let d=1;16*d<n;d++)for(let a=0;a+16*d<n;a++){const e=a+16*d,id=end.length;end.push(e);pending[e]++;for(let j=0;j<17;j++)members[a+j*d].push(id)}
const hits=new Int16Array(end.length),ban=new Int16Array(n),points=[],out=[],bounds=[[1,17],[2,34],[3,51],[4,62],[5,73],[6,85],[8,102]].filter(q=>q[1]<=n&&q[0]<=k);let missing=end.length,nodes=0;
function go(prev,e){nodes++;const rank=points.length;if(k===rank){if(!missing&&mandatory.every(x=>points.includes(x)))out.push([...points]);return}while(e<n&&!pending[e])e++;let lo=Math.max(prev+1,n-17*(k-rank)),hi=Math.min(e,n-1,prev+17);for(const r of mandatory)if(r>prev)hi=Math.min(hi,r);
for(const [t,w]of bounds){const earlier=rank-t;if(earlier>=-1)hi=Math.min(hi,(earlier===-1?-1:points[earlier])+w);if(k-rank===t)lo=Math.max(lo,n-w)}
const needed=mandatory.filter(x=>x>prev);if(needed.length&&k-rank===needed.length)lo=Math.max(lo,Math.min(...needed));
for(let j=lo;j<=hi;j++){if(ban[j]||blue.has(j))continue;for(const id of members[j])if(!hits[id]++){missing--;pending[end[id]]--}for(const a of points)if(2*j-a<n)ban[2*j-a]++;points.push(j);go(j,e);if(firstOnly&&out.length)return;points.pop();for(const a of points)if(2*j-a<n)ban[2*j-a]--;for(const id of members[j])if(!--hits[id]){missing++;pending[end[id]]++}}}go(-1,0);return {n,k,mandatory,prohibited,firstOnly,nodes,models:out.length,out}}
if(require.main===module){let rows=[];for(let k=0;k<=10;k++){const r=enumerate(133,k);if(r.models)throw Error('unexpected red profile');rows.push([k,r.nodes,r.models])}console.log(JSON.stringify(rows))}
module.exports={enumerate};
