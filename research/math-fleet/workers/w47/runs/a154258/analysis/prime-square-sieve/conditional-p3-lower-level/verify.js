function verify(){
  const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
  const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return [a/g,b/g]};
  const D=s=>{let [a,b=""]=s.split(".");return Q(BigInt(a+b),10n**BigInt(b.length))};
  const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>add(a,Q(-b[0],b[1])),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]);
  const lt=(a,b)=>a[0]*b[1]<b[0]*a[1],show=a=>a[0]+"/"+a[1],min=(a,b)=>lt(a,b)?a:b,check=(x,label)=>{if(!x)throw Error(label)};
  const logLower=(x,N=100)=>{let t=div(sub(x,Q(1)),add(x,Q(1))),t2=mul(t,t),p=t,s=Q(0);for(let k=0;k<N;k++){s=add(s,div(p,Q(2*k+1)));p=mul(p,t2)}return mul(Q(2),s)};
  const n=20000n,scale=10n**22n,eta=Q(1,4000),rows=[];
  for(let row of [{A:"0.713",a:"0.15",b:"0.698",EH:"0.714"},{A:"0.718",a:"0.17",b:"0.697",EH:"0.719"}]){
    let {A,a,b,EH}=Object.fromEntries(Object.entries(row).map(([k,v])=>[k,D(v)]));let s=div(A,a);
    check(lt(Q(4),s)&&lt(s,Q(5)),"lower ratio");
    check(lt(add(A,D("0.0001")),EH)&&lt(b,A),"distribution and cutoff");
    let f=div(logLower(sub(s,Q(1))),s);
    let Fub=v=>{if(!lt(Q(3),v))return div(Q(1),v);check(lt(v,Q(5)),"upper ratio");let t=sub(v,Q(3));return min(Q(1,3),div(add(Q(1),div(mul(t,t),Q(4))),v))};
    let step=div(sub(b,a),Q(n));let total=0n;
    for(let k=0n;k<n;k++){let l=add(a,mul(Q(k),step)),rr=add(l,step);let v=div(sub(A,rr),a);let upper=mul(mul(step,sub(div(Q(1),l),div(Q(1),b))),Fub(v));check(upper[0]>=0n,"positive integral");total+=(upper[0]*scale+upper[1]-1n)/upper[1]}
    let I=Q(total,scale);let T=add(sub(div(D("2.0001"),b),Q(1)),div(add(I,eta),sub(f,eta)));
    check(lt(T,D("2.995")),"strict threshold");
    rows.push({...row,intervals:Number(n),f_lower_floor_1e18:(f[0]*10n**18n/f[1]).toString(),I_upper:show(I),T_upper_ceil_1e18:((T[0]*10n**18n+T[1]-1n)/T[1]).toString()});
  }return {status:"PASS",exact:"BigInt rational with outward rounding",rows};
}
console.log(JSON.stringify(verify(),null,2));
