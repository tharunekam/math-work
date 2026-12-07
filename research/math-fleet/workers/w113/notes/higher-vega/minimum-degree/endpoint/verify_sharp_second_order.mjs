function replay() {
  const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
  const frac=(a,b=1n)=>{a=BigInt(a);b=BigInt(b); if(!b)throw Error('zero denominator');const g=gcd(a,b)*(b<0n?-1n:1n);return [a/g,b/g];};
  const fadd=(x,y)=>frac(x[0]*y[1]+x[1]*y[0],x[1]*y[1]);
  const fmul=(x,y)=>frac(x[0]*y[0],x[1]*y[1]);
  const fneg=x=>frac(-x[0],x[1]);
  const fsub=(x,y)=>fadd(x,fneg(y));
  const fdiv=(x,y)=>frac(x[0]*y[1],x[1]*y[0]);
  const F0=frac(0),F1=frac(1);
  const C=(a,b=1,e=0)=>{const v=frac(a,b);return v[0]?new Map([[e,v]]):new Map();};
  function add(...ps){const r=new Map();for(const p of ps)for(const [e,x] of p){const w=fadd(r.get(e)||F0,x);if(w[0])r.set(e,w);else r.delete(e);}return r;}
  function two(p,q){const r=new Map();for(const [i,a]of p)for(const[j,b]of q){const k=i+j,c=fadd(r.get(k)||F0,fmul(a,b));if(c[0])r.set(k,c);else r.delete(k);}return r;}
  const prod=(...ps)=>ps.reduce(two,C(1));
  const neg=p=>prod(C(-1),p), sub=(p,q)=>add(p,neg(q)), sq=p=>two(p,p);
  const evalAt=(p,x)=>{let r=F0;for(const[e,v]of p){const y=e<0?fdiv(F1,x):x;const power=frac(y[0]**BigInt(Math.abs(e)),y[1]**BigInt(Math.abs(e)));r=fadd(r,fmul(v,power));}return r;};
  function terms(p){return [...p.entries()].sort((x,y)=>x[0]-y[0]).map(([power,c])=>({power,coefficient:c.join('/')}));}
  const rows=[],checks=[];
  const equal=(name,x,y)=>{if(sub(x,y).size)throw Error(name+': '+JSON.stringify(terms(sub(x,y))));rows.push({name,residual_laurent_coefficients:[]});};
  const lower=(name,x,y)=>{if(x[0]*y[1]>=y[0]*x[1])throw Error(name);checks.push({name,left:x.join('/'),right:y.join('/')});};
  const q=C(1,1,1),qinverse=C(1,1,-1),A=sub(C(4,5),q),p0=prod(C(1,5),qinverse),r=prod(C(2),A);
  const K=prod(C(25),sq(q),A),beta=C(125,1,2), betaSquared=sq(beta);
  const half=C(1,2), twoFifths=C(2,5), fifth=C(1,5);
  const d=prod(qinverse,sub(C(-1,5),prod(sub(C(1),prod(C(2),p0)),r)));
  const b2=add(C(-2,25),prod(C(3,10),A),prod(C(2),sub(C(1),prod(C(2),p0)),sq(A)));
  const C2=prod(betaSquared,b2);
  equal('stationary square, constant coefficient',prod(fifth,sub(A,r)),prod(C(-1,5),K,sq(p0)));
  equal('stationary square, linear coefficient',prod(r,q),prod(twoFifths,K,p0));
  equal('stationary square, quadratic coefficient',prod(C(-1,5),K),prod(C(-1,5),K));
  equal('inner pair triangle coefficient',prod(K,sq(p0)),A);
  equal('triangle-to-mass conversion',prod(beta,sq(p0),fifth),C(1));
  equal('cost on putting every inner edge',add(C(-2,25),prod(r,fifth),neg(prod(sq(r),p0)),prod(twoFifths,K,sq(p0)),prod(half,sub(sq(r),prod(K,sq(p0))))),b2);
  equal('lower optimizer first derivative',add(prod(q,d),fifth,prod(sub(C(1),prod(C(2),p0)),r)),C(0));
  const min2=add(C(-2,25),prod(add(prod(q,d),fifth),r),prod(sub(half,p0),sq(r)));
  const tri2=add(prod(twoFifths,p0,sub(d,p0)),prod(half,sq(p0)));
  equal('physical optimizer second variation',sub(min2,prod(K,tri2)),b2);
  equal('mass-density rescaling of second variation',prod(sq(prod(fifth,sq(p0))),C2),b2);
  const qlo=frac(6249,12500),qhi=frac(6251,12500),amin=evalAt(A,qhi),amax=evalAt(A,qlo),pmax=evalAt(p0,qlo),pmin=evalAt(p0,qhi);
  lower('uniform positive primary-clique multiplier',F0,fmul(amin,fsub(fmul(frac(4),amin),F1)));
  lower('convexity of clique-block physical choice',pmax,frac(1,2));
  lower('attracting cross degree above one third',frac(1,3),pmin);
  lower('exceptional minimizer above zero',F0,fmul(frac(2),amin));lower('exceptional minimizer below one',fmul(frac(2),amax),F1);
  const variationMin=fadd(frac(-2,25),fadd(fmul(frac(3,10),amin),fmul(frac(2),fmul(fsub(F1,fmul(frac(2),pmax)),fmul(amin,amin)))));
  lower('positive second variation on entire mass interval',F0,variationMin);
  const x=frac(1,2),atHalf={A:evalAt(A,x),p0:evalAt(p0,x),r:evalAt(r,x),d:evalAt(d,x),K:evalAt(K,x),mass_coefficient:evalAt(b2,x),T2_coefficient:evalAt(C2,x)};
  if(atHalf.T2_coefficient.join('/')!=='2875/64'||atHalf.K.join('/')!=='15/8')throw Error('half specialization');
  const tri3=add(prod(fifth,add(sq(d),neg(prod(C(4),p0,d)),sq(p0))),prod(p0,d),neg(prod(half,sq(p0))),C(1,6));
  const beta3=neg(prod(sq(r),d));
  const tri1=prod(fifth,sq(p0));
  const c3mass=add(beta3,neg(prod(K,tri3)),neg(prod(C(2),C2,tri1,tri2)));
  const C3=prod(c3mass,beta,beta,beta);
  const atHalf3=evalAt(C3,frac(1,2));
  lower('positive cubic obstruction at a half',frac(0),atHalf3);
  const intervalMid=frac(1,2), intervalRadius=frac(1,12500);
  function binom(n,k){let z=1n;for(let j=1;j<=k;j++)z=z*BigInt(n-j+1)/BigInt(j);return z;}
  const exps=[...C3.keys()];
  if(Math.min(...exps)<0)throw Error('C3 is not ordinary polynomial');
  let totalShiftError=frac(0);
  for(let k=1;k<=Math.max(...exps);k++){
    let ck=frac(0);
    for(const [power,c] of C3) if(power>=k) ck=fadd(ck,fmul(c,frac(binom(power,k),2n**BigInt(power-k))));
    const scalar=ck[0]<0n?fneg(ck):ck;
    totalShiftError=fadd(totalShiftError,fmul(scalar,frac(1,12500n**BigInt(k))));
  }
  lower('positive cubic obstruction throughout mass interval',totalShiftError,atHalf3);
  const fsum=xs=>xs.reduce(fadd,F0);
  const less=(a,b)=>a[0]*b[1]<b[0]*a[1];
  const pos=x=>less(F0,x)?x:F0;
  const abs=x=>less(x,F0)?fneg(x):x;
  const energy=z=>fsum(z.map((v,i)=>fmul(v,z[(i+2)%5])));
  let hingeRows=0,nonzeroInterpolations=0; const physical=[];
  for (const qv of [qlo,frac(1,2),qhi]) {
    const pv=evalAt(p0,qv),rv=evalAt(r,qv),kv=evalAt(K,qv),av=evalAt(A,qv);
    const uv=fsub(fmul(frac(5),qv),frac(2)),zcenter=fmul(pv,frac(1,5));
    const oneMinusR=fsub(F1,rv);
    for(let code=0;code<3126;code++) {
      const z=[];let digits=code;
      for(let j=0;j<5;j++){z.push(code===3125?zcenter:frac(digits%5,20));digits=Math.floor(digits/5);}
      const delta=z.map(v=>fsub(v,zcenter)),ell=[];
      for(let j=0;j<5;j++)for(const dir of [-1,1])ell.push(fsum([delta[j],delta[(j+dir+5)%5],fmul(uv,delta[(j+2*dir+10)%5])]));
      const impro=fmul(frac(1,10),fsum(ell.map(v=>fadd(fmul(rv,pos(v)),fmul(oneMinusR,pos(fneg(v)))))));
      const penalty=fmul(kv,energy(delta));
      const adaptive=fsub(fmul(av,frac(1,5)),fmul(frac(1,10),fsum(ell.map(v=>pos(fneg(v))))));
      const oldGap=fsub(fmul(kv,energy(z)),adaptive),newGap=fadd(impro,penalty);
      if(fsub(oldGap,newGap)[0]||less(newGap,F0))throw Error('exact hinge identity');
      const theta=impro[0]?fdiv(pos(fneg(penalty)),impro):F0;
      if(less(theta,F0)||less(F1,theta)||less(fadd(penalty,fmul(theta,impro)),F0))throw Error('variance interpolation');
      if(theta[0])nonzeroInterpolations++;hingeRows++;
    }
    for(const den of [1000,10000,100000]) {
      const t=frac(1,den),a=fsub(F1,t),pt=fadd(pv,fmul(evalAt(d,qv),t));
      const slope=fadd(fsub(fmul(qv,pt),frac(1,5)),fmul(t,frac(1,5)));
      const h=fdiv(fneg(slope),fmul(frac(2),fsub(frac(1,2),pt)));
      if(!less(F0,h)||!less(h,t))throw Error('physical attaining h');
      const raw=fsum([fmul(fmul(av,t),frac(1,5)),fmul(frac(-2,25),fmul(t,t)),fmul(slope,h),fmul(fsub(frac(1,2),pt),fmul(h,h))]);
      const tris=fsum([fmul(frac(1,5),fmul(t,fmul(fmul(a,a),fmul(pt,pt)))),fmul(frac(1,2),fmul(a,fmul(fmul(t,t),fmul(pt,pt)))),fmul(frac(1,6),fmul(t,fmul(t,t)))]);
      const resid=abs(fsub(fsub(raw,fmul(kv,tris)),fmul(evalAt(C2,qv),fmul(tris,tris))));
      if(less(fmul(frac(50),fmul(t,fmul(t,t))),resid))throw Error('exact quadratic truncation');
      physical.push({q:qv.join('/'),b:t.join('/'),checked_cubic_error_in_block_mass:true});
    }
  }
  return {format:1,clique_lower_cubic_at_half:atHalf3.join('/'),clique_lower_cubic_terms:terms(C3),cubic_uniform_positive_lower:fsub(atHalf3,totalShiftError).join('/'),physical_hinge_rows:hingeRows,nonzero_occupancy_interpolations:nonzeroInterpolations,exact_clique_constructions:physical,parameter:'q',mass_interval:[qlo.join('/'),qhi.join('/')],symbolic_identities:rows,strict_interval_checks:checks,exact_sharp_coefficient_laurent_terms:terms(C2),at_half:Object.fromEntries(Object.entries(atHalf).map(([k,v])=>[k,v.join('/')]))};
}
console.log(JSON.stringify(replay(),null,2));
