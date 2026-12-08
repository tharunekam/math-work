const mod=(v,p)=>((v%p)+p)%p;
const result={host_lifts:0,original_sites:0,wrapped_windows:0,active_sites:0,
  lifted_polynomial_values:0,mixed_phase_products:0,negative_affine_arguments:0};
for(const p of [3,5,7,11,13,17,19])for(let K=1;K<=p;++K)for(let W=1;W<=p;++W)
for(let q=1;q<=p;++q){if((W-1)*q+K>p)continue;
  for(let a=0;a<p;++a){const wraps=a+(W-1)*q>=p,s=wraps?a-p:a;
    for(let j=0;j<W;++j){const y=s+j*q,r=mod(a+j*q,p);
      if((r<K)!==(0<=y&&y<K)||(r<K&&r!==y))throw Error('incorrect support lift');
      ++result.original_sites;if(r<K)++result.active_sites;
    }
    if(wraps)++result.wrapped_windows;++result.host_lifts;
  }
}
const value=(cs,x)=>cs.reduceRight((s,a)=>s*x+a,0n);
for(const p0 of [5n,7n,11n])for(const p1 of [7n,13n])for(let d=0;d<=6;++d){
  const c0=Array.from({length:d+1},(_,i)=>BigInt(i*i+3*i+2));
  const c1=Array.from({length:d+1},(_,i)=>BigInt(3*i*i+2*i+5));
  for(const q0 of [-2n,1n,3n])for(const q1 of [-1n,1n,2n])for(let j=-11n;j<=13n;++j){
    const x=-14n+q0*(5n+q1*j),y=5n+q1*j;
    const u=value(c0,x),v=value(c1,y);
    const z0=mod(value(c0.map(c=>mod(c,p0)),mod(x,p0)),p0);
    const z1=mod(value(c1.map(c=>mod(c,p1)),mod(y,p1)),p1);
    if(z0!==mod(u,p0)||z1!==mod(v,p1))throw Error('coefficient or signed-index lift');
    for(const a of [-1n,1n])for(const b of [-1n,1n]){
      if(mod(a*z0*p1+b*z1*p0,p0*p1)!==mod(a*u*p1+b*v*p0,p0*p1))throw Error('mixed-host phase');
      ++result.mixed_phase_products;
    }
    if(x<0n||y<0n)++result.negative_affine_arguments;result.lifted_polynomial_values+=2;
  }
}
console.log(JSON.stringify(result));
