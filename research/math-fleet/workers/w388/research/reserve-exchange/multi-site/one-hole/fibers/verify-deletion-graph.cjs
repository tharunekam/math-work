function checkDeleted(entry, mask, r) {
  const k=entry.k,K=k*(k+1)/2;
  const edges=[];
  for(let i=1;i<k;i++)for(let j=i+1;j<k;j++)edges.push([i,j]);
  const gone=new Set(),E=edges.filter((_,j)=>(mask>>j)&1);
  for(const [i,j] of E){
    const idx=entry.tags.findIndex(tag=>tag.length===2&&tag.includes(i+'x')&&tag.includes(j+'x'));
    if(idx<0)throw Error('missing edge');
    gone.add(idx);
  }
  const primes=entry.prime_rows.map(BigInt),original=entry.marked_sites.map(BigInt);
  const marks=original.filter((_,i)=>!gone.has(i)),stride=BigInt(entry.small_dilation);
  let candidate=stride;
  for(let i=1;i<r;i++){
    while(original.concat(marks).some(x=>primes.some(p=>(x-candidate)%p===0n)))candidate+=stride;
    if(candidate>BigInt(entry.interval_site_count)-1n)throw Error('extra mark exceeds interval');
    marks.push(candidate);candidate+=stride;
  }
  if(marks.length>30)throw Error('set mask too short');
  const opts=primes.map(p=>{const memo=new Map();for(let i=0;i<marks.length;i++){const a=marks[i]%p;memo.set(a,(memo.get(a)||0)|(1<<i));}return [0,...memo.values()]});
  const pc=x=>{let n=0;while(x){x&=x-1;n++}return n};
  const limit=K-E.length,upper=[0];for(let i=k-1;i>=0;i--)upper.unshift(upper[0]+Math.max(...opts[i].map(pc)));
  let optimizers=0,pure=0;
  function enumerate(i,union,cls){
    if(pc(union)+upper[i]<limit)return;
    if(i===k){if(pc(union)!==limit)throw Error('overcovered');
      optimizers++;if(cls.every((a,j)=>pc(a & ~cls.reduce((s,b,t)=>s|(j===t?0:b),0))===1))pure++;
      return;}
    for(const a of opts[i])enumerate(i+1,union|a,[...cls,a]);
  }
  enumerate(0,0,[]);
  function falling(n,j){let a=1;for(let i=0;i<j;i++)a*=n-i;return a;}
  const D=h=>{let c=0;for(let z=0;z<(1<<h);z++){const j=pc(z);c+=(j%2?-1:1)*falling(r+h-j,h-j);}return c;};
  const cliques=Array(k).fill(0);
  for(let H=0;H<(1<<(k-1));H++){
    const verts=Array.from({length:k-1},(_,i)=>i+1).filter(i=>H&(1<<(i-1)));
    if(verts.every(a=>verts.every(b=>a>=b||E.some(([i,j])=>i===a&&j===b))))cliques[verts.length]++;
  }
  const predicted=r-1+2*cliques.reduce((s,n,h)=>s+n*D(h),0);
  if(predicted!==optimizers||pure<2)throw Error(JSON.stringify({k,mask,r,predicted,optimizers,pure}));
  return {k,mask,r,s:E.length,cliques,patterns:opts.reduce((p,o)=>p*o.length,1),optimum:limit,optimizers,pure};
}
const tables=require('./prime-row-examples.json').examples;
const results=[];
for (const e of tables.filter(e=>e.k<=5)) {
  const edges=(e.k-1)*(e.k-2)/2;
  for(let m=0;m<2**edges;m++)for(const r of [1,2,3])results.push(checkDeleted(e,m,r));
}
for(const m of [0,1,3,5,127,511,1023,701])for(const r of [1,2])results.push(checkDeleted(tables[3],m,r));
const total=results.reduce((sum,q)=>sum+q.patterns,0);
if(results.length!==238||total!==235565203)throw Error('case count');
console.log(JSON.stringify({cases:results.length,effective_assignments:total}));
