// Exact ordinary signed cube energies for genuine real and imaginary components;
// exactly cover the original good starts by translated disjoint progression grids.
const mod=(x,p)=>(x%p+p)%p;
const digits=(i,p,n)=>Array.from({length:n},()=>{const d=i%p;i=Math.floor(i/p);return d;});
const result={cycle_fields:0,complete_grids:0,covered_site_checks:0,complex_windows:0,
  complex_cubes:0,nonzero_real_outputs:0,nonzero_imaginary_outputs:0,strict_energy_comparisons:0};
for(const p of [3,5,7,11]){
  for(let mask=0;mask<2**p;++mask){
    const V=Array.from({length:p},(_,j)=>(mask>>j)&1),size=V.reduce((s,x)=>s+x,0);
    for(let K=1;K<=p;++K)for(let q=1;q<p;++q){
      const r=Math.floor(p/K);let a=0,best=-1,avg=0;
      for(let u=0;u<p;++u){let cnt=0;for(let j=0;j<r;++j)cnt+=V[mod(u+j*K*q,p)];
        avg+=cnt;if(cnt>best){best=cnt;a=u;}}
      if(avg!==r*size||2*K*best<size)throw Error('covered cardinality');
      const cells=new Set();for(let j=0;j<r;++j)for(let h=0;h<K;++h){
        const x=mod(a+q*(j*K+h),p);if(cells.has(x))throw Error('grid collision');cells.add(x);
      }
      ++result.complete_grids;result.covered_site_checks+=cells.size;
    }
  }
  ++result.cycle_fields;
}
for(const [m,p] of [[2,5],[2,7],[3,7],[3,11],[4,7],[4,11]]) for(let b=0;b<4;++b){
  const K=Math.floor(3*p/4),V=Array.from({length:2**m},(_,u)=>digits(u,2,m));
  const eps=V.map(v=>(m-v.reduce((s,x)=>s+x,0))%2?-1:1);
  const profile=Array.from({length:p},(_,x)=>{
    if(x>=K||(b+x)%7===6)return -1;return mod(x*x*x+b*x+(x%2===0?1:0),4);
  });
  const C=[0,0],R=[0,0],I=[0,0];
  for(let y=0;y<p**(m+1);++y){const d=digits(y,p,m+1);let phase=0,pR=1,pI=1,hit=true;
    for(let u=0;u<V.length;++u){
      const x=mod(V[u].reduce((s,v,i)=>s+v*d[i+1],d[0]),p),k=profile[x];
      if(k<0){hit=false;break;}
      phase+=eps[u]*k;pR*=([1,0,-1,0])[k];pI*=([0,1,0,-1])[k];
    }
    if(hit){const j=mod(phase,4);C[j%2]+=(j<2?1:-1);R[0]+=pR;I[0]+=pI;}
    ++result.complex_cubes;
  }
  if(C[1]||C[0]<0||R[0]<0||I[0]<0||C[0]>2**(2**m)*Math.max(R[0],I[0]))throw Error('real projection');
  if(R[0])++result.nonzero_real_outputs;if(I[0])++result.nonzero_imaginary_outputs;
  if(C[0]<2**(2**m)*Math.max(R[0],I[0]))++result.strict_energy_comparisons;
  ++result.complex_windows;
}
console.log(JSON.stringify(result));
