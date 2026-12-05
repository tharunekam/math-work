// Run with Node.js. No floating-point arithmetic is used in the inequalities.
const rows=[
  [0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826],
  [0,4,7,27,32,93,137,212,355,500,667,864,2006,2615,3195,4006,4425,5358,6275],
  [0,4,7,27,32,93,137,212,355,500,667,864]
];
function verify(row, weights, offset) {
  const n=row.length, L=row[n-1], mult=new Map();
  for(let i=0;i<n;i++)for(let j=i;j<n;j++)for(let k=j;k<n;k++){
    const s=row[i]+row[j]+row[k]; if(mult.has(s))throw Error('non-B3 row');mult.set(s,true);
  }
  const ordered=new Map();
  for(let i=0;i<n;i++)for(let j=0;j<n;j++)for(let k=0;k<n;k++){
    const s=row[i]+row[j]+row[k];ordered.set(s,(ordered.get(s)??0n)+weights[i]*weights[j]*weights[k]);
  }
  const norm=weights.reduce((s,w)=>s+w*w,0n), moment=[...ordered.values()].reduce((s,w)=>s+w*w,0n);
  if(moment>6n*norm**3n)throw Error('ordered sixth moment inequality');
  let spatial=0n,levels=0;
  for(let scale=1;scale<=L;scale*=2){
    const shift=offset(levels,L);const cells=new Map();
    for(let i=0;i<n;i++){
      const k=Math.floor((row[i]*scale+shift)/L);
      cells.set(k,(cells.get(k)??0n)+weights[i]);
    }
    const c=[...cells.values()].reduce((s,w)=>s+w*w,0n);
    spatial+=BigInt(scale)*c**3n; levels++;
  }
  const rhs=20250n*BigInt(L)*norm**3n;
  if(spatial>rhs)throw Error('multiresolution bound');
  return {n,L,levels,ordered_sixth_moment:String(moment),spatial:String(spatial),rhs:String(rhs)};
}
const entries=[];
for(const row of rows){
  const schemes=[row.map(()=>1n),row.map((_,i)=>BigInt((i*7+3)%11)),row.map((_,i)=>i%3===1?1n:0n)];
  for(let k=0;k<schemes.length;k++)entries.push(verify(row,schemes[k],(j,L)=>(j*j*97+k*223)%L));
}
console.log(JSON.stringify(entries,null,2));
