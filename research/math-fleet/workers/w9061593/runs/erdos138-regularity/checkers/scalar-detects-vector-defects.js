function run() {
  function tuples(n,k,a=0,prefix=[],out=[]) {
    if(k===0){out.push(prefix);return out}
    for(let i=a;i<n;i++) tuples(n,k-1,i,prefix.concat(i),out);
    return out;
  }
  let instances=0, proper=0, functionals=0, scalarSubsets=0, vectorEqualities=0, collisionsRejected=0;
  for(const p of [5,7,11,13,17,19]) for(const k of [2,3]) for(let mode=0;mode<8;mode++) {
    const mod=x=>(x%p+p)%p, a=[0,1,2,3], f=a.map(x=>[mod((mode+1)*x+(x===3?1:0)),mod(3*x+(x===3?mode:0)),mod(x+(x===3?mode+1:0))]);
    const sums=tuples(a.length,k).map(idx=>({idx,h:mod(idx.reduce((s,i)=>s+a[i],0)),v:[0,1,2].map(j=>mod(idx.reduce((s,i)=>s+f[i][j],0)))}));
    const pairs=[];const defects=new Map();
    for(const s of sums)for(const t of sums)if(s.h===t.h){
      const v=s.v.map((x,i)=>mod(x-t.v[i]));
      defects.set(v.join(','),v);pairs.push([s,t,v]);
    }
    if(defects.size>=p)continue;
    proper++;instances++;let chosen=0;
    for(let i=0;i<p;i++)for(let j=0;j<p;j++)for(let l=0;l<p;l++) {
      const ell=v=>mod(i*v[0]+j*v[1]+l*v[2]);
      if([...defects.values()].some(v=>v.some(Boolean)&&!ell(v))) {collisionsRejected++;continue;}
      functionals++;if(chosen++>=3)continue;
      for(let mask=1;mask<16;mask++){const applicable=pairs.filter(([s,t])=>s.idx.concat(t.idx).every(a=>(mask>>a)&1));if(applicable.some(([s,t])=>ell(s.v)!==ell(t.v)))continue;
        scalarSubsets++;for(const [s,t,v] of applicable){if(v.some(Boolean))throw Error('scalar lifted to a false vector equality');vectorEqualities++;}
      }
    }
    if(!chosen)throw Error('union bound failed');
  }
  if(!vectorEqualities||!collisionsRejected||!scalarSubsets)throw Error('empty replay');
  return {instances,proper,functionals,scalarSubsets,vectorEqualities,collisionsRejected};
}
console.log(JSON.stringify(run(),null,2));
