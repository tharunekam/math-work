function verify(){
 const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
 const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<=0n)throw Error("denominator");let g=gcd(a,b);return [a/g,b/g]};
 const D=s=>{let [a,b=""]=s.split(".");return Q(BigInt(a+b),10n**BigInt(b.length))};
 const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>add(a,Q(-b[0],b[1])),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]);
 const lt=(a,b)=>a[0]*b[1]<b[0]*a[1],check=(v,m)=>{if(!v)throw Error(m)}, floor=(a,k=12)=>String(a[0]*10n**BigInt(k)/a[1]);
 const pow=(a,n)=>{let b=Q(1);while(n--)b=mul(b,a);return b};
 const logBounds=x=>{let t=div(sub(x,Q(1)),add(x,Q(1))),t2=mul(t,t),p=t,s=Q(0);for(let k=0;k<40;k++){s=add(s,div(p,Q(2*k+1)));p=mul(p,t2)}let l=mul(Q(2),s);return [l,add(l,div(mul(Q(2),p),mul(Q(81),sub(Q(1),t2))))]};
 let harmonic=Q(0);for(let k=1;k<=32;k++)harmonic=add(harmonic,Q(1,k));
 let gammaUpper=sub(sub(harmonic,mul(Q(5),logBounds(Q(2))[0])),Q(1,66));
 check(lt(gammaUpper,D("0.57761")),"gamma bound");
 let xg=D("0.57761"),term=Q(1),exp=term;for(let k=1;k<=20;k++){term=div(mul(term,xg),Q(k));exp=add(exp,term)}
 let next=div(mul(term,xg),Q(21));exp=add(exp,div(next,sub(Q(1),div(xg,Q(22)))));
 check(lt(exp,D("1.782")),"Euler exponential bound");
 const rows=[{a:"0.09",beta:"0.501466",b:"0.61",c:"0.455",T:"3.976232409472232465",f:"0.999599946070689328"},{a:"0.103",beta:"0.500225",b:"0.596",c:"0.448",T:"3.995892736915833445",f:"0.9265"}];
 return {gamma_upper_floor12:floor(gammaUpper),exp_upper_floor12:floor(exp),rows:rows.map(row=>{
  const {a,beta,b,c,T,f}=Object.fromEntries(Object.entries(row).map(([k,v])=>[k,D(v)]));
  const ell=sub(D("1.99999"),mul(Q(3),beta)),x=div(sub(D("0.9999"),beta),mul(Q(2),a));
  check(lt(c,ell)&&lt(ell,beta)&&lt(beta,b),"range");check(lt(Q(2),x)&&lt(x,Q(3)),"x range");
  let xs=mul(x,x),L=sub(add(sub(mul(Q(4),xs),mul(mul(Q(2),xs),logBounds(x)[1])),Q(1)),mul(Q(4),x));
  let correction=div(pow(sub(x,Q(2)),4),mul(Q(3),mul(x,sub(x,Q(1)))));
  let H=add(L,correction);check(lt(Q(0),H),"positive H");
  let K=div(D("3.564"),mul(a,H)),W=mul(sub(f,D("0.0005")),sub(Q(4),T)),bad=mul(div(add(K,D("0.001")),Q(4)),logBounds(div(beta,ell))[1]),slack=sub(W,bad);
  check(lt(D("0.0002"),slack),"strict total slack");
  return {a:row.a,beta:row.beta,H_lower_floor12:floor(H),correction_floor12:floor(correction),slack_floor12:floor(slack),margin_after_errors_floor12:floor(sub(slack,D("0.0002"))),status:"PASS"};
 })};
}
console.log(JSON.stringify(verify(),null,2));
