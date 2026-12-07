'use strict';
// Enumerate all equal s-subset moment sums, discard shared sites, check support orbit degrees.
function audit(p,h,s){
  const powers=Array.from({length:p},(_,x)=>Array.from({length:h},(_,j)=>{let z=1;for(let i=0;i<=j;i++)z=z*x%p;return z;}));
  const buckets=new Map(),sets=[],a=[];
  function rec(start){
    if(a.length===s){
      const vals=a.map(x=>powers[x]),key=Array.from({length:h},(_,j)=>vals.reduce((u,v)=>(u+v[j])%p,0)).join(',');
      const bits=a.reduce((m,x)=>m|(1n<<BigInt(x)),0n);const bucket=buckets.get(key)||[];bucket.push(bits);buckets.set(key,bucket);return;
    }
    for(let x=start;x<=p-s+a.length;x++){a.push(x);rec(x+1);a.pop();}
  }
  rec(0);
  const all=new Map();let count=0;
  for(const v of buckets.values())for(let j=0;j<v.length;j++)for(let k=0;k<j;k++)if((v[j]&v[k])===0n){
    const b=v[j]|v[k];all.set(b,(all.get(b)||0)+1);count++;
  }
  const degrees=Array(p).fill(0);let duplicate=0,more=0;
  for(const [m,v] of all){if(v>1){duplicate++;more+=v-1;}for(let i=0;i<p;i++)if(m&(1n<<BigInt(i)))degrees[i]++;}
  if(degrees.some(x=>x!==degrees[0])||degrees[0]*p!==2*s*all.size)throw Error('transitive degree failed');
  if(s<2*(h+1)&&duplicate)throw Error('small-order support has two bipartitions');
  return {p,h,s,unordered_disjoint_pairs:count,distinct_supports:all.size,degree:degrees[0],multiply_partitioned_supports:duplicate,excess_bipartitions:more};
}
function run(){return [[11,2,3],[17,2,3],[23,2,3],[31,2,3],[11,3,4],[17,3,4],[23,3,4],[31,3,4],[13,2,4],[17,2,4],[17,3,5],[17,4,5],[13,2,6],[17,2,6]].map(x=>audit(...x))}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));
