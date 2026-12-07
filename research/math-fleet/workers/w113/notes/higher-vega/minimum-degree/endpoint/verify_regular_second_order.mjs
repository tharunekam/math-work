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
  const h1=l=>sum(q(3,40),div(l,q(20)));
  const h2=l=>sub(q(3,100),div(l,q(40)));
  const h3=l=>sub(q(1,40),mul(q(3,80),l));
  function profile(l) {return cmp(l,q(-3,5))<=0?h1(l):cmp(l,q(-2,5))<=0?h2(l):h3(l);}
  const sstar=l=>min(q(1),max(omega,sub(degree,l)));
  const base=s=>cmp(s,omega)<0?sum(q(-2,25),mul(q(3,20),s)):sum(q(1,50),div(s,q(40)));
  function upper(l,s) {const net=sub(add(l,s),degree);return sub(sub(base(s),mul(q(3,80),positive(net))),mul(q(1,20),positive(neg(net))));}
  const comparisons=[];
  function eq(name,a,b) {if(cmp(a,b))throw Error(name);comparisons.push({name,value:out(a)});}
  function lt(name,a,b) {if(cmp(a,b)>=0)throw Error(name);comparisons.push({name,left:out(a),right:out(b)});}
  eq('first knot left and right',h1(q(-3,5)),h2(q(-3,5)));
  eq('second knot left and right',h2(q(-2,5)),h3(q(-2,5)));
  eq('unconstrained regular coefficient',mul(sq(q(125,4)),profile(q(-3,5))),q(5625,128));
  eq('exact two-fifths coefficient',mul(sq(q(125,4)),profile(q(0))),q(3125,128));
  lt('unique positive net, distinct surplus is costly',q(3,10),mul(K,q(18,100)));
  lt('unique positive net, same label surplus is costly',q(9,20),mul(K,q(38,100)));
  eq('specific degree correction distinct-label mass',sub(q(3,10),mul(K,q(1,5))),q(-3,40));
  eq('first pair slope before .8 and before switch',sum(q(3,20),q(1,20)),q(1,5));
  eq('first pair slope before .8 and after switch',sub(q(3,20),q(3,80)),q(9,80));
  eq('second pair slope after .8 and before switch',sum(q(1,40),q(1,20)),q(3,40));
  eq('second pair slope after .8 and after switch',sub(q(1,40),q(3,80)),q(-1,80));

  let enumerated=0;
  for(let lnum=-140;lnum<=140;lnum++) {
    const l=q(lnum,35),crit=sstar(l),best=profile(l);
    for(let snum=0;snum<=96;snum++) {
      const s=q(snum,96);
      if(cmp(upper(l,s),best)>0||(!cmp(upper(l,s),best)&&cmp(s,crit))) throw Error('sharp profile');
      for(const x of [q(0),q(1,2),q(1),q(3,5)]) {
        const v=sub(x,sq(x)),gate=sum(q(-2,25),mul(q(3,20),s),mul(sub(degree,div(s,q(2))),v));
        const den= sub(div(x,q(2)),q(3,10));
        const before=sum(q(-2,25),div(x,q(5)),neg(mul(sq(x),degree)),q(3,25),
          mul(den,sub(degree,s)),mul(q(1,2),mul(s,sub(sq(x),q(3,10)))));
        if(cmp(gate,before))throw Error('second variation identity');
      }
      enumerated++;
    }
    if(cmp(upper(l,crit),best))throw Error('maximizer does not attain');
  }

  const series=(...a)=>[0,1,2,3].map(i=>a[i]||q(0));
  const sadd=(a,b)=>a.map((v,i)=>add(v,b[i]));
  const ssum=(...ps)=>ps.reduce(sadd,series());
  function smul(a,b){return a.map((_,i)=>sum(...a.slice(0,i+1).map((v,j)=>mul(v,b[i-j]))));}
  const sprod=(...ps)=>ps.reduce(smul,series(q(1)));
  function sdiv(a,b){const out=series();for(let i=0;i<4;i++)out[i]=div(sub(a[i],sum(...out.slice(0,i).map((v,j)=>mul(v,b[i-j])))),b[0]);return out;}
  const t=series(q(0),q(1)),one=series(q(1)),a=series(q(1),q(-1)),tt=smul(t,t);
  const sneg=x=>smul(series(q(-1)),x),ssub=(x,y)=>sadd(x,sneg(y)),S=(n,d=1)=>series(q(n,d)),sr=[];
  for(const fixed of [false,true]){
    const sd=fixed?sdiv(S(4,5),sadd(one,t)):ssub(one,tt);
    const pp=fixed?sdiv(S(2,5),sadd(one,t)):sdiv(ssub(smul(S(2,5),a),smul(sd,t)),ssub(one,smul(S(2),t)));
    const extra=fixed?sdiv(tt,ssub(one,tt)):series();
    const w=smul(S(1,5),a),h=smul(S(1,2),t),k=ssub(S(1,2),h);
    const beta=ssum(sprod(w,ssub(k,smul(S(2),w))),sprod(extra,w,ssub(k,w)),sprod(pp,h,k),sprod(S(1,2),sd,h,h));
    const tri=ssum(sprod(S(5),w,w,w,extra,sadd(one,extra)),sprod(S(5),t,w,w,sadd(one,extra),pp,pp),sprod(S(1,2),a,t,t,sd,pp,pp),sprod(S(1,6),t,t,t,sd,sd,sd));
    const C2=fixed?q(3125,128):q(5625,128),left=ssub(ssub(ssub(beta,S(1,50)),smul(S(15,8),tri)),sprod(series(C2),tri,tri));
    for(let i=0;i<3;i++)if(left[i][0])throw Error('lower expansion through quadratic');
    const cubic=div(left[3],prod(tri[1],tri[1],tri[1]));
    if(cmp(cubic,q(0))<=0)throw Error('original regular curves require positive genuine cubic');
    sr.push({case:fixed?'fixed_2_over_5':'free_regular',original_beta_coefficients:beta.map(out),original_T_coefficients:tri.map(out),T2:C2.join('/'),attained_cubic:cubic.join('/')});
  }
  function P(...coefficients){return coefficients.map(n=>q(n));}
  function padd(a,b){return Array.from({length:Math.max(a.length,b.length)},(_,i)=>add(a[i]||q(0),b[i]||q(0)));}
  function psub(a,b){return padd(a,b.map(neg));}
  function pmul(a,b){const r=Array.from({length:a.length+b.length-1},()=>q(0));for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]=add(r[i+j],mul(a[i],b[j]));return r;}
  function ppow(a,k){let r=P(1);for(let i=0;i<k;i++)r=pmul(r,a);return r;}
  const pscale=(a,s)=>a.map(x=>mul(x,s));
  const bn=P(1,4,2,-2),bd=P(50,50),tn=P(0,12,27,8,-15),td=pscale(ppow(P(1,1),3),q(375));
  let residual=psub(pmul(psub(bn,pscale(bd,q(1,50))),ppow(td,2)),padd(pscale(pmul(pmul(tn,td),bd),q(15,8)),pscale(pmul(ppow(tn,2),bd),q(3125,128))));
  while(residual.length&&!residual[residual.length-1][0])residual.pop();
  const stripped=residual.slice(3);
  if(residual.slice(0,3).some(x=>x[0])||!stripped[0][0])throw Error('wrong cubic endpoint order');
  const bernstein=[];
  for(let j=0;j<stripped.length;j++){
    let value=stripped[j];
    value=mul(value,q(1,6n**BigInt(j)));
    bernstein.push(value);
  }
  function choose(n,k){let a=1n;for(let i=1;i<=k;i++)a=a*BigInt(n-i+1)/BigInt(i);return a;}
  const controls=bernstein.map((_,k)=>sum(...bernstein.slice(0,k+1).map((v,j)=>mul(v,q(choose(k,j),choose(bernstein.length-1,j))))));
  if(controls.some(x=>cmp(x,q(0))<=0))throw Error('cubic bound not positive throughout regular fixed range');
  const rationalCurve={parameter:'0<t<=1/6',beta_num:bn.map(out),beta_den:bd.map(out),T_num:tn.map(out),T_den:td.map(out),
    cubic_residual_numerator_divided_by_t_cubed:stripped.map(out),bernstein_controls_on_zero_to_one_sixth:controls.map(out)};
  const constructions=[];
  for(const l of [q(-3),q(-3,5),q(-1,2),q(-2,5),q(0),q(1,4),q(2)]) {
    let final;
    for(const den of [1000,10000,100000]) {
      const t=q(1,den),a=sub(q(1),t),s=min(sstar(l),sub(q(1),sq(t)));
      const d=sum(degree,mul(l,sq(t))),p=div(sub(d,mul(s,t)),a);
      const y=div(sum(mul(sub(q(1),mul(q(2),t)),sub(d,degree)),mul(sub(s,degree),sq(t))),mul(degree,sq(a)));
      const w=div(a,q(5)), allowed=sum(q(1),min(y,q(0))),extra=positive(y);
      if(cmp(sum(mul(p,a),mul(s,t)),d)||cmp(sum(mul(p,t),prod(q(2),w,add(allowed,extra))),d))throw Error('exact regularity');
      const c0=sum(prod(allowed,w,sub(half,mul(q(2),w))),mul(extra,sub(mul(w,half),sq(w))));
      const c1=sub(div(p,q(2)),mul(w,add(allowed,extra))),c2=sub(div(s,q(2)),p);
      const betaAt=h=>sum(c0,mul(c1,h),mul(c2,sq(h)));
      const candidates=[q(0),t];
      if(cmp(c2,q(0))>0)candidates.push(max(q(0),min(t,div(neg(c1),mul(q(2),c2)))));
      const beta=candidates.map(betaAt).reduce(min);
      const tris=sum(prod(q(5),w,w,w,allowed,extra,add(allowed,extra)),prod(t,q(5),sq(w),add(allowed,extra),sq(p)),
        prod(a,sq(t),div(s,q(2)),sq(p)),div(prod(t,t,t,s,s,s),q(6)));
      const b0=mul(q(125,4),tris),measured=div(sub(d,degree),sq(b0));
      const coeff=div(sub(sub(beta,level),mul(K,tris)),sq(b0));
      const discrepancy=abs(sub(coeff,profile(l)));
      if(cmp(discrepancy,mul(q(1000),t))>=0||cmp(abs(sub(l,measured)),mul(q(5000),t))>=0)throw Error('physical profile control');
      final={lambda:out(l),target_density:out(sstar(l)),limiting_profile:out(profile(l)),
        exact_regular_at_all_three_scales:true,last_exceptional_mass:out(t),last_absolute_profile_error:out(discrepancy)};
    }
    constructions.push(final);
  }
  return {format:1,normalization:'lambda=(d-2/5)/((125/4)*T)^2',exact_coefficients:comparisons,
    profile_mesh_cases:enumerated,full_fixed_degree_curve:rationalCurve,positive_cubic_constructions:sr,physical_constructions:constructions,exact_lower_scales:['1/1000','1/10000','1/100000']};
}
console.log(JSON.stringify(replay(),null,2));
