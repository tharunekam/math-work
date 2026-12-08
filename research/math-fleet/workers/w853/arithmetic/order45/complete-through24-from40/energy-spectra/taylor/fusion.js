'use strict';
function apply(tables,proofs){for(const {L,D,lo,hi,global,rows}of proofs){const v=tables.find(x=>x.scaleDelta===D&&x.lo===lo&&x.hi===hi);if(!v)throw Error('matching scale grid');
 for(const [k,x]of Object.entries(global))v[k]=Math.min(v[k],x.upper);
 if(!rows)continue;if(rows.length!==23||v.bounds.length!==23)throw Error('reflected row count');v.bounds=v.bounds.map(([a,b],i)=>[Math.max(a,rows[i][0]),Math.min(b,rows[i][1])]);if(v.bounds.some(([a,b])=>a>b))throw Error('site intersection');v.row[0]=Math.min(v.row[0],Math.max(...v.bounds.map(x=>x[1])));
 const all=[...v.bounds,...v.bounds.slice(0,22).reverse()],unit=45000000n,ceil=x=>(x+unit-1n)/unit;v.avg2=Math.min(v.avg2,Number(ceil(all.reduce((s,[,b])=>s+BigInt(b)**2n,0n))));
 for(let mid=250000;mid<=350000;mid+=1000){const cost=Number(ceil(all.reduce((s,[a,b])=>s+BigInt(Math.max(Math.abs(a-mid),Math.abs(b-mid)))**2n,0n)));if(cost<v.variance2){v.variance2=cost;v.center=mid;}}}return tables;}
function calculate(n,L,c,graph,lo,hi,D,G,R,withRows){const global=G.globalMoments(n,L,c,graph,lo,hi,D),rows=withRows?Array.from({length:Math.ceil(n/2)},(_,i)=>{const v=R.rowMoments(n,L,c,graph,lo,hi,D,i);return [-v.negative2.upper,v.a2.upper];}):null;return {L,D,lo,hi,global,rows};}
module.exports={apply,calculate};