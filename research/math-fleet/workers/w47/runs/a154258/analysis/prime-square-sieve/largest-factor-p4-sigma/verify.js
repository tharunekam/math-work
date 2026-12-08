// Exact rational verification of the improved balanced-P4 exclusion.
function verify(){
 const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
 const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<=0n)throw Error("denominator");let g=gcd(a,b);return [a/g,b/g]};
 const D=s=>{let [a,b=""]=s.split(".");return Q(BigInt(a+b),10n**BigInt(b.length))};
 const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>add(a,Q(-b[0],b[1])),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]);
 const lt=(a,b)=>a[0]*b[1]<b[0]*a[1], show=a=>a[0]+"/"+a[1], check=(v,m)=>{if(!v)throw Error(m)};
 const logUpper=x=>{let t=div(sub(x,Q(1)),add(x,Q(1))),t2=mul(t,t),p=t,s=Q(0);for(let k=0;k<40;k++){s=add(s,div(p,Q(2*k+1)));p=mul(p,t2)}return add(mul(Q(2),s),div(mul(Q(2),p),mul(Q(81),sub(Q(1),t2))))};
 const rows=[{a:"0.09",beta:"0.5014",b:"0.61",c:"0.455",T:"3.976232409472232465",f:"0.999599946070689328"},{a:"0.103",beta:"0.50022",b:"0.596",c:"0.448",T:"3.995892736915833445",f:"0.9265"}];
 return rows.map(row=>{
  const {a,beta,b,c,T,f}=Object.fromEntries(Object.entries(row).map(([k,v])=>[k,D(v)]));
  const ell=sub(D("1.99999"),mul(Q(3),beta)), x=div(sub(D("0.9999"),beta),mul(Q(2),a));
  check(lt(c,ell)&&lt(ell,beta)&&lt(beta,b),"range");check(lt(Q(2),x)&&lt(x,Q(3)),"x range");
  const xs=mul(x,x), H=sub(add(sub(mul(Q(4),xs),mul(mul(Q(2),xs),logUpper(x))),Q(1)),mul(Q(4),x));
  check(lt(Q(0),H),"positive H");
  const K=div(D("3.6"),mul(a,H)), W=mul(sub(f,D("0.0005")),sub(Q(4),T)), bad=div(mul(add(K,D("0.001")),sub(beta,ell)),mul(Q(4),ell)), slack=sub(W,bad);
  check(lt(D("0.0002"),slack),"strict total slack");
  const floor6=Number((slack[0]*1000000n)/slack[1])/1000000;
  return {a:row.a,beta:row.beta,ell:show(ell),x:show(x),H_lower_floor_6:Number((H[0]*1000000n)/H[1])/1000000,slack_lower_floor_6:floor6,margin_after_errors_lower_floor_6:floor6-.0002,status:"PASS"};
 });
}
console.log(JSON.stringify(verify(),null,2));
