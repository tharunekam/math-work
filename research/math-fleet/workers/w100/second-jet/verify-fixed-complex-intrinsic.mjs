// Replay the universal bidegree identities and the five complete rank controls.
function verify() {
  const p=1009;
  const mod=a=>((a%p)+p)%p;
  let state=711;
  const next=()=>((state=(state*48271)%2147483647)%p);
  const sum=v=>mod(v.reduce((a,b)=>a+b,0));
  const dot=(x,y)=>sum(x.map((a,i)=>a*y[i]));
  const add=(...vs)=>vs[0].map((_,i)=>sum(vs.map(v=>v[i])));
  const mul=(a,v)=>v.map(x=>mod(a*x));
  const make=(n,f)=>Array.from({length:n},(_,i)=>f(i));
  const sym=(a,b,c)=>[a,b,c].sort((x,y)=>x-y).join(',');
  const tensor=(n,d)=>make(n,i=>make(n,j=>make(n,k=>d[sym(i,j,k)]||0)));
  const evalT=(t,x,y)=>t.map(m=>dot(m.map(row=>dot(row,y)),x));
  const slices=(t,x)=>t.map(m=>m.map(row=>dot(row,x)));
  const mv=(m,x)=>m.map(row=>dot(row,x));
  let tested=0;
  function eq(x,y,label){if(JSON.stringify(x)!==JSON.stringify(y))throw Error(label);++tested}
  // Split-complex coordinates evaluate z and its formal conjugate w independently.
  // The conjugate coefficient tensors are independently varied as well.
  for(const n of [1,2,3,4])for(let q=0;q<12;q++){
    function randomTensor(){const m={};for(let i=0;i<n;i++)for(let j=i;j<n;j++)for(let k=j;k<n;k++)m[sym(i,j,k)]=next();return tensor(n,m)}
    const t=randomTensor(),b=randomTensor();
    const u=make(n,randomTensor),v=make(n,randomTensor),bu=make(n,randomTensor),bv=make(n,randomTensor);
    const ev=(a,d,x,y)=>make(n,i=>dot(d,a.map(s=>evalT(s,x,y)[i])));
    const z=make(n,next),w=make(n,next),h=evalT(t,z,z),f=evalT(b,w,w);
    const j=(d,bd,x,y)=>add(ev(u,d,x,y),ev(v,bd,x,y));
    const bj=(bd,d,x,y)=>add(ev(bu,bd,x,y),ev(bv,d,x,y));
    const raw=add(mul(2,evalT(b,w,bj(w,z,z,z))),mul(5,j(f,h,w,w)),mul(-4,j(z,w,w,h)));
    const c04=mul(5,ev(u,f,w,w));
    const c31=add(mul(2,evalT(b,w,ev(bv,z,z,z))),mul(-4,ev(u,z,w,h)));
    const c22=add(mul(2,evalT(b,w,ev(bu,w,z,z))),mul(5,ev(v,h,w,w)),mul(-4,ev(v,w,w,h)));
    eq(raw,add(c04,c31,c22),'quartic bidegrees');
    const e=make(n,()=>make(n,next)),a=make(n,next),c=make(n,next),y=make(n,next);
    const tr=(x,v,z)=>dot(evalT(t,x,mv(e,v)),z);
    const pol=(x,v,z)=>mod(tr(x,v,z)+tr(v,x,z));
    eq(mod(pol(a,c,y)+pol(y,c,a)-pol(a,y,c)),mod(2*tr(a,c,y)),'cyclic kernel-factorization identity');
  }
  function inverse(a) {let b=1,e=p-2;while(e){if(e&1)b=b*a%p;a=a*a%p;e>>=1}return b}
  function rankCase(label,n,coefficients) {
    const t=tensor(n,coefficients), blocks=[];
    for(let dir=0;dir<n;dir++)for(let i=0;i<n;i++)for(let j=i;j<n;j++)for(let k=j;k<n;k++){
      const perms=new Map();
      for(const a of [[i,j,k],[i,k,j],[j,i,k],[j,k,i],[k,i,j],[k,j,i]])perms.set(a.join(','),a);
      blocks.push({dir,perms:[...perms.values()]});
    }
    const cols=2*blocks.length,pivots=Array(cols), proofs=[];
    const basis=(b,x,y)=>{const v=make(n,()=>0);for(const [i,j,k] of b.perms)v[i]=mod(v[i]+x[j]*y[k]);return v};
    function insert(input,sample,index){const r=Int32Array.from(input);for(let i=0;i<cols;i++){const a=r[i];if(!a)continue;
      if(!pivots[i]){const inv=inverse(a);for(let j=i;j<cols;j++)r[j]=r[j]*inv%p;pivots[i]=r;proofs.push([sample,index]);return}
      const q=pivots[i];for(let j=i;j<cols;j++)r[j]=mod(r[j]-a*q[j]);
    }}
    for(let sample=0;sample<180&&proofs.length<cols;sample++){
      const z=make(n,next),w=make(n,next),h=evalT(t,z,z),f=evalT(t,w,w),tz=slices(t,z),tw=slices(t,w);
      const rows=make(3*n,()=>new Int32Array(cols));
      blocks.forEach((b,j)=>{
        const zz=basis(b,z,z),ww=basis(b,w,w),zf=basis(b,z,f),wh=basis(b,w,h);
        const wzz=mv(tw,zz),zww=mv(tz,ww);
        for(let i=0;i<n;i++){
          rows[i][j]=mod(h[b.dir]*zz[i]);
          rows[n+i][j]=mod(-2*w[b.dir]*zf[i]);rows[n+i][blocks.length+j]=mod(w[b.dir]*zww[i]);
          rows[2*n+i][j]=mod(2*w[b.dir]*wzz[i]);
          rows[2*n+i][blocks.length+j]=mod(5*h[b.dir]*ww[i]-4*w[b.dir]*wh[i]);
        }
      });
      rows.forEach((row,i)=>insert(row,sample,i));
    }
    if(proofs.length!==cols)throw Error(label+' rank='+proofs.length+'/'+cols);
    return {label,complexDimension:n,unknowns:cols,rank:proofs.length,prime:p,pivotSamples:proofs.at(-1)[0]+1};
  }
  return {seed:711,coefficientComparisons:tested,ranks:[
    rankCase('ternary nonsemisimple regular Hessian',3,{'0,0,1':1,'2,2,2':3}),
    rankCase('complete binary pencil with singular Hessian',5,{'0,3,3':2,'1,3,4':1,'2,4,4':2}),
    rankCase('binary pencil with a spectator',6,{'0,3,3':2,'1,3,4':1,'2,4,4':2,'3,5,5':2,'4,4,5':3,'5,5,5':1}),
    rankCase('binary pencil with two spectators',7,{'0,3,3':2,'1,3,4':1,'2,4,4':2,'3,5,5':1,'4,5,6':2,'5,6,6':3,'6,6,6':1,'4,4,5':1}),
    rankCase('four-quadrics ternary pencil',7,{'0,4,5':1,'1,5,5':2,'2,5,6':1,'3,6,6':2,'4,4,6':1})]};
}

console.log(JSON.stringify(verify(), null, 2));
