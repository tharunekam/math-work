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

  const zero=q(0),one=q(1),d0=q(2,5),k0=q(15,8), h0=q(9,200);
  function check(a,b,msg){if(cmp(a,b))throw Error(msg+': '+out(a)+' '+out(b));}
  function le(a,b,msg){if(cmp(a,b)>0)throw Error(msg);}
  function model(l,e) {
    const L=sub(l,e);
    if(cmp(L,q(-3,5))>=0) {
      const right=cmp(L,q(-2,5))>=0;
      return {regular:true,L,s:right?q(4,5):sub(d0,L),H:right?sub(q(1,40),mul(q(3,80),L)):sub(q(3,100),div(L,q(40)))};
    }
    const tau=min(q(1,25),min(e,div(sub(sub(e,l),q(3,5)),q(2))));
    const c=add(half,mul(q(5,2),tau)),h=sub(q(1,20),mul(q(5,4),tau));
    const U=cmp(add(add(l,q(3,5)),tau),zero)<=0?zero:div(h,q(2));
    return {regular:false,tau,c,P:sub(h,U),U,k:sub(q(-3,5),tau),s:one,H:sub(add(h0,div(tau,q(20))),mul(q(5,8),sq(tau)))};
  }
  function dual(l,e,P,U){const c=sub(q(3,5),mul(q(2),add(P,U))),g=sum(sq(c),q(-3,10),mul(q(2),P));
    return sum(q(1,25),neg(mul(add(l,d0),U)),div(positive(g),q(10)),mul(e,max(P,U)));}
  function primal(s,k,z,x){return sum(q(1,25),div(x,q(5)),neg(mul(d0,sq(x))),prod(half,sub(sq(x),q(3,10)),s),
                                     mul(sub(div(x,q(2)),q(3,10)),k),neg(mul(q(3,40),z)));}
  const count={exact_parameter_cases:0,two_degree_models:0,closed_deficit_budget:0,physical_dual_comparisons:0};
  const sample=[];
  for(let i=-30;i<=15;i++)for(let j=0;j<=40;j++){
    const l=q(i,24),e=q(j,40),M=model(l,e),threshold=add(q(1,25),positive(add(l,q(16,25))));
    const unr=q(23,500);le(M.H,unr,'unrestricted');if((!cmp(M.H,unr))!==(cmp(e,threshold)>=0))throw Error('saturation threshold');
    if(!M.regular){const {c,P,U,k,tau}=M;le(q(0),P,'P');le(zero,U,'U');le(U,q(3,80),'allowed edit charge');
      check(M.H,dual(l,e,P,U),'dual prices tight');check(M.H,primal(one,k,q(0),c),'physical clique upper equality');
      const budget=add(tau,positive(add(add(l,q(3,5)),tau)));le(budget,e,'actual two-atom shortfall');
      if(cmp(tau,q(1,25))<0){check(budget,e,'boundary budget');count.closed_deficit_budget++;}
      const range=[q(0),q(1,5),q(2,5),half,q(3,5),q(4,5),q(1)];
      for(const x of range)le(M.H,primal(one,k,zero,x),'actual minimum selector');
      count.two_degree_models++;
    }else{
      const strong=cmp(M.L,q(-2,5))>=0;
      const P=strong?q(0):q(1,40),U=strong?q(3,80):q(1,40);
      check(dual(l,e,P,U),M.H,'two regular planes');
    }
    for(const u of [zero,q(1,80),q(1,40),q(3,80)])for(const p of [zero,q(1,160),q(1,80),q(1,40),q(1,20)]){
      if(cmp(add(p,u),q(1,20))>0)continue;le(M.H,dual(l,e,p,u),'universal upper prices');count.physical_dual_comparisons++;}
    count.exact_parameter_cases++;
  }
  // Measure the original two block degree classes and all selected triangles at finite, nonzero T.
  for(const l of [q(-1),q(-16,25),q(-3,5),q(-1,4),zero,q(1,4)])for(const e of [q(0),q(1,100),q(1,25),q(13,20),q(17,25),q(4,5),one]){
    const M=model(l,e);let last;
    for(const N of [1000,10000,100000]){
      const b=q(1,N),a=sub(one,b),w=div(a,q(5)),s=min(M.s,sub(one,sq(b)));
      let p,y,dB,dU;
      if(M.regular){const d=add(d0,mul(M.L,sq(b)));p=div(sub(d,mul(s,b)),a);
        y=div(sum(mul(sub(one,mul(q(2),b)),sub(d,d0)),mul(sub(s,d0),sq(b))),mul(d0,sq(a)));
      }else{p=add(d0,mul(M.k,b));y=zero;}
      const good=add(one,min(zero,y)),bad=positive(y);
      dB=add(mul(a,p),mul(b,s));
      dU=add(mul(b,p),prod(q(2),w,add(good,bad)));
      const T=sum(prod(q(5),w,w,w,good,bad,add(good,bad)),prod(q(5),b,w,w,add(good,bad),p,p),prod(half,a,b,b,s,p,p),div(prod(b,b,b,s,s,s),q(6)));
      const b0=mul(q(125,4),T),dstar=add(d0,mul(l,sq(b0)));
      const D=add(mul(a,positive(sub(dstar,dU))),mul(b,positive(sub(dstar,dB))));
      const c0=add(prod(good,w,sub(half,mul(q(2),w))),prod(bad,w,sub(half,w)));
      const c1=sub(mul(half,p),mul(w,add(good,bad))),c2=sub(div(s,q(2)),p),test=[zero,b];
      if(cmp(c2,zero)>0)test.push(max(zero,min(b,div(neg(c1),mul(q(2),c2)))));
      const beta=test.map(h=>sum(c0,mul(c1,h),mul(c2,sq(h)))).reduce(min);
      const ratio=div(sub(sub(beta,q(1,50)),mul(k0,T)),sq(b0)),actualBudget=div(D,sq(b0));
      le(positive(sub(actualBudget,e)),mul(q(50),b),'finite physical budget remainder');
      le(abs(sub(ratio,M.H)),mul(q(50),b),'finite physical payoff remainder');
      last={lambda:out(l),budget:out(e),limit_profile:out(M.H),two_degree:!M.regular,normalized_cost_error:out(sub(ratio,M.H)),
        measured_budget:out(actualBudget),exceptional_mass:out(b)};
    }sample.push(last);}
  return {parameters:'lambda: (degree floor-2/5)/b0^2, e: mean deficit budget/b0^2, b0=125T/4',exact_tests:count,finite_physical_models:sample.length*3,
    exact_d_equals_2_over_5_budget_knots:['2/5','3/5','17/25'],unrestricted_profile:'23/500',physical:sample};
}
console.log(JSON.stringify(replay(),null,2));
