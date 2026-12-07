function replay() {
  function gcd(a,b) {return b ? gcd(b,a%b) : (a<0n ? -a : a);}
  function q(a,b=1n) {a=BigInt(a);b=BigInt(b);if(!b)throw Error('zero denominator');const g=gcd(a,b)*(b<0n?-1n:1n);return [a/g,b/g];}
  const add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
  const mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]), div=(a,b)=>q(a[0]*b[1],a[1]*b[0]);
  const neg=a=>q(-a[0],a[1]), sub=(a,b)=>add(a,neg(b)),sq=a=>mul(a,a);
  const sum=(...a)=>a.reduce(add,q(0)),prod=(...a)=>a.reduce(mul,q(1));
  const cmp=(a,b)=>a[0]*b[1]<b[0]*a[1]?-1:a[0]*b[1]>b[0]*a[1]?1:0;
  const min=(a,b)=>cmp(a,b)<0?a:b,max=(a,b)=>cmp(a,b)>0?a:b;
  const positive=a=>max(a,q(0)),abs=a=>max(a,neg(a)),out=a=>a.join('/');
  const K=q(15,8),degree=q(2,5),level=q(1,50),half=q(1,2),omega=q(4,5);

  const penalty=(l,s)=>sum(mul(q(3,80),positive(sub(add(l,s),degree))),mul(q(1,20),positive(sub(degree,add(l,s)))));
  const base=s=>sum(q(-2,25),mul(q(3,20),s)), nu=u=>mul(q(2,5),abs(u));
  function value(l,s,u,x){return sum(base(s),neg(penalty(l,s)),mul(sub(degree,div(s,q(2))),sub(x,sq(x))),prod(degree,u,sub(x,half)));}
  function optimumX(s,u){const a=sub(div(s,q(2)),degree);if(cmp(a,q(0))<=0)return cmp(u,q(0))<0?q(1):q(0);
    return min(q(1),max(q(0),sub(half,div(mul(degree,u),mul(q(2),a)))));}
  function profileS(l,u,s){return value(l,s,u,optimumX(s,u));}
  function envelope(l,u,s){
    const a=sub(div(s,q(2)),degree),v=nu(u);
    const delta=cmp(a,v)>0?neg(add(div(a,q(4)),div(sq(v),mul(q(4),a)))):neg(div(v,q(2)));
    return sum(base(s),delta,neg(penalty(l,s)));}
  const free=u=>cmp(abs(u),q(1,4))<=0?sub(q(9,200),mul(q(2,5),sq(u))):sub(q(7,100),div(abs(u),q(5)));
  // Inner fixed-degree branch is 1/40 - sqrt(10)*|u|/50; check it in the exact quadratic field below.
  const fixedOuter=u=>sub(q(19,400),div(abs(u),q(5)));
  const fixedMiddle=u=>sub(q(9,400),mul(q(2,5),sq(u)));
  const ensure=(b,t)=>{if(!b)throw Error(t)};
  const eq=(a,b,t)=>ensure(cmp(a,b)===0,t);
  let triples=0, controls=0;
  for(let j=-20;j<=20;j+=2)for(let k=-16;k<=16;k++)for(let i=0;i<=20;i++){
    const l=q(j,10),u=q(k,40),s=q(i,20),v=profileS(l,u,s),x=optimumX(s,u);
    eq(v,envelope(l,u,s),'completed square');eq(v,profileS(l,neg(u),s),'complement');
    for(const x2 of [q(0),q(1,4),half,q(3,4),q(1)])ensure(cmp(v,value(l,s,u,x2))<=0,'min over physical x');
    ensure(cmp(v,free(u))<=0,'free envelope');eq(free(u),profileS(q(-3,5),u,q(1)),'free attainment');triples++;}
  // An exact ordered field Q(sqrt(10)) handles both branches of the optimal density, including the radical strip.
  const ff=(a,b=q(0))=>[a,b],FA=(x,y)=>ff(add(x[0],y[0]),add(x[1],y[1])),FN=x=>ff(neg(x[0]),neg(x[1])),
    FS=(x,y)=>FA(x,FN(y)),FM=(x,y)=>ff(add(mul(x[0],y[0]),prod(q(10),x[1],y[1])),add(mul(x[0],y[1]),mul(x[1],y[0]))),
    FD=(x,y)=>{const d=sub(sq(y[0]),mul(q(10),sq(y[1]))),r=FM(x,ff(y[0],neg(y[1])));return ff(div(r[0],d),div(r[1],d));};
  function sign(x){const [a,b]=x,sa=cmp(a,q(0)),sb=cmp(b,q(0));if(!sa)return sb;if(!sb||sa===sb)return sa;
    return sa*cmp(sq(a),mul(q(10),sq(b)));}
  const FC=(a,b)=>sign(FS(a,b)),f=(n,d=1)=>ff(q(n,d)),Fp=x=>FC(x,f(0))>0?x:f(0), fmax=(a,b)=>FC(a,b)>0?a:b, fmin=(a,b)=>FC(a,b)<0?a:b;
  const optS=(l,u)=>fmin(f(1),fmax(FS(f(2,5),ff(l)),FA(f(4,5),ff(q(0),mul(q(2),nu(u))))));
  function HF(l,u,s){const a=FS(FD(s,f(2)),f(2,5)),v=ff(nu(u)),net=FS(FA(ff(l),s),f(2,5));
    const loss=FA(FM(f(3,80),Fp(net)),FM(f(1,20),Fp(FN(net))));
    const dd=FC(a,v)>0?FN(FA(FD(a,f(4)),FD(FM(v,v),FM(f(4),a)))):FN(FD(v,f(2)));
    return FA(FA(FS(f(-2,25),loss),FM(f(3,20),s)),dd);}
  function Hfixed(u){const v=abs(u);if(cmp(mul(q(160),sq(v)),q(1))<=0)return ff(q(1,40),neg(div(v,q(50))));
    return ff(cmp(v,q(1,4))<=0?fixedMiddle(u):fixedOuter(u));}
  for(let j=-16;j<=8;j++)for(let k=-20;k<=20;k++){
    const l=q(j,16),u=q(k,60),s=optS(l,u),h=HF(l,u,s);
    if(!j)ensure(!FC(h,Hfixed(u)),'three fixed-degree segments');
    for(let i=0;i<=40;i++){const trial=q(i,40);ensure(FC(ff(envelope(l,u,trial)),h)<=0,'field maximizer');controls++;}}
  const physical=[];let expansions=0;
  for(const u of [q(-1,3),q(-1,4),q(-1,12),q(-1,16),q(0),q(1,30),q(1,9),q(1,4),q(2,5)])
  for(const l of [q(-1),q(-3,5),q(-9,20),q(0),q(1,7)]){
    let final;
    for(const N of [1000,10000,100000]) {
      const t=q(1,N),a=sub(q(1),t),target=optS(l,u),rootFloor=q(3162277660168379n,1000000000000000n);
      const s=min(sub(q(1),sq(t)),add(target[0],mul(target[1],rootFloor)));
      const d=sum(degree,mul(l,sq(t))),p=div(sub(d,mul(s,t)),a);
      const y=div(sum(mul(sub(q(1),mul(q(2),t)),sub(d,degree)),mul(sub(s,degree),sq(t))),mul(degree,sq(a)));
      const w=div(a,q(5)),good=add(q(1),min(q(0),y)),bad=positive(y);
      eq(add(mul(a,p),mul(t,s)),d,'exact B physical degree');eq(add(prod(q(2),w,add(good,bad)),mul(t,p)),d,'exact U physical degree');
      const tr=sum(prod(q(5),w,w,w,good,bad,add(good,bad)),prod(q(5),t,sq(w),add(good,bad),sq(p)),prod(half,a,sq(t),s,sq(p)),div(prod(t,t,t,s,s,s),q(6)));
      const b0=mul(q(125,4),tr),mass=sum(half,mul(u,b0)),level=sub(div(mass,q(5)),q(2,25));
      const c0=sum(prod(good,w,sub(mass,mul(q(2),w))),prod(bad,w,sub(mass,w)));
      const c1=sub(mul(p,mass),mul(w,add(good,bad))),c2=sub(div(s,q(2)),p);
      const betaAt=h=>sum(c0,mul(c1,h),mul(c2,sq(h))),tests=[q(0),t];
      if(cmp(c2,q(0))>0)tests.push(min(t,max(q(0),div(neg(c1),mul(q(2),c2)))));
      const beta=tests.map(betaAt).reduce(min),measured=div(sub(d,degree),sq(b0)),co=div(sub(sub(beta,level),mul(K,tr)),sq(b0)),opt=HF(l,u,target);
      const err=FS(ff(co),opt);ensure(FC(f(500,N),err)>0&&FC(err,f(-500,N))>0,'physical attained error');
      ensure(cmp(abs(sub(measured,l)),mul(q(5000),t))<0,'regular detuning');expansions++;
      final={xi:out(u),lambda:out(l),best_density_Q_sqrt10:target.map(out),profile_Q_sqrt10:opt.map(out),last_mass:out(t),last_signed_error_Q_sqrt10:err.map(out)};
    }physical.push(final);}
  return {normalization:'b0=125 T/4; q=1/2+xi*b0; lambda=(d-2/5)/b0^2; quadratic coefficient per b0^2 after subtracting L(q)+(15/8)T',exact_minimization_triples:triples,exact_ordered_field_maximizer_checks:controls,finite_parameter_regular_models:expansions,last_samples:physical};
}
console.log(JSON.stringify(replay(),null,2));
