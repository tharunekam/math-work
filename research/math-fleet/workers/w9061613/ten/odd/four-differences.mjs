import {pairs,strip,signature} from '../../signed-colors/profiles/signed-transfer.mjs';
function diagonalProjection(depth, triples, prior) {
  const z=strip(depth), right=pairs.map(p=>z.partners(z.prefix(p,13)));
  const widths=[51,53,55], oriented=(i,r)=>r?triples[i].map(([x,y])=>[y,x]):triples[i];
  const flags=new Map(), snapshots=new Map();
  const needed=new Set();
  if(prior) for(const rows of prior)for(const [a,b,c,t] of rows){needed.add(a);needed.add(t)}
  else for(let i=0;i<triples.length;i++)needed.add(i);
  const labels=new Map();
  const same=(x,y)=>x.size===y.size&&[...x].every(k=>y.has(k));
  for(const i of needed)for(const swap of [0,1]){
    const pp=oriented(i,swap).filter(p=>p[1]<depth);
    const key=pp.map(p=>p.join(',')).sort().join(';');
    labels.set(i+','+swap,key);
    if(flags.has(key))continue;
    const found=[];const hist=new Map();let s=z.prefix(pp,15);
    let stable=null;
    for(let n=30;n<=90;n++){
      if(n>=36&&same(hist.get(n-6),s)){stable=n-6;break}
      hist.set(n,s);s=z.next(s,0);
    }
    if(stable===null)throw Error('no period at '+depth+' '+key);
    for(const n of widths){
      const k=n<stable?n:stable+(n-stable)%6;
      const cur=hist.get(k);
      found.push(right.map(target=>{for(const a of cur)if(target.has(a))return true;return false}));
    }
    flags.set(key,found);snapshots.set(key,stable);
  }
  const out=widths.map(()=>[]);
  const good=(w,a,b,c,t)=> {
    const f=(i,s,q)=>flags.get(labels.get(i+','+s))[w][q];
    return f(a,0,c)&&f(a,1,b^1)&&f(t,0,b)&&f(t,1,c^1);
  };
  if(prior) for(let w=0;w<3;w++)for(const row of prior[w]) {if(good(w,...row))out[w].push(row)}
  else for(let w=0;w<3;w++)for(let b=0;b<4;b++)for(let c=0;c<4;c++){
    const A=[],T=[];
    for(let i=0;i<triples.length;i++){
      const f=(s,q)=>flags.get(labels.get(i+','+s))[w][q];
      if(f(0,c)&&f(1,b^1))A.push(i);if(f(0,b)&&f(1,c^1))T.push(i);
    }
    for(const a of A)for(const t of T)out[w].push([a,b,c,t]);
  }
  return {depth,pattern_count:flags.size,maximum_period_start:Math.max(...snapshots.values()),out};
}

export function oddClassification(triples) {
  const {out,pattern_count,maximum_period_start}=diagonalProjection(5,triples);
  const classes=[];
  for(const [i,n] of [51,53,55].entries()){
    const excess=r=>r<n%3 ? 1:0;
    const target=[excess(0)-excess(1),excess(0)-excess(2),excess(0)-excess(1),excess(0)-excess(2)];
    const survivors=[];
    for(const [a,b,c,d] of out[i]){
      let sum=[0,0,0,0];
      for(const [corner,points] of [triples[a],pairs[b],pairs[c],triples[d]].entries())
        for(const [x,y] of points){
          const contrib=signature(corner&2?n-1-x:x,corner&1?n-1-y:y);
          sum=sum.map((v,j)=>v+contrib[j]);
        }
      if(sum.every((v,j)=>v===target[j]))survivors.push([a,b,c,d]);
    }
    classes.push({side_residue:n%6,target,after_four_edges:out[i].length,survivors});
  }
  return {depth:5,projection_count:pattern_count,largest_period_start:maximum_period_start,period:6,classes};
}

if(typeof process!=='undefined'&&process.argv[1]?.endsWith('four-differences.mjs')){
  const {readFileSync}=await import('node:fs');
  const triples=JSON.parse(readFileSync(process.argv[2],'utf8')).triples;
  console.log(JSON.stringify(oddClassification(triples),null,2));
}
