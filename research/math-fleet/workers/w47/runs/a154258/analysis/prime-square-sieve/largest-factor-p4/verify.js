function verify(){
  const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
  const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b===0n)throw Error("zero");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return [a/g,b/g]};
  const D=s=>{let [a,b=""]=s.split(".");return Q(BigInt(a+b),10n**BigInt(b.length))};
  const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>add(a,Q(-b[0],b[1])),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]);
  const lt=(a,b)=>a[0]*b[1]<b[0]*a[1],show=a=>a[0]+"/"+a[1],check=(x,label)=>{if(!x)throw Error(label)};
  const logBounds=(x,N=80)=>{let t=div(sub(x,Q(1)),add(x,Q(1))),t2=mul(t,t),p=t,s=Q(0);for(let k=0;k<N;k++){s=add(s,div(p,Q(2*k+1)));p=mul(p,t2)}s=mul(Q(2),s);return [s,add(s,div(mul(Q(2),p),mul(Q(2*N+1),sub(Q(1),t2))))]};
  let l2=logBounds(Q(2)),l3=logBounds(Q(3)),l25=logBounds(Q(25,16));check(lt(l2[1],D("0.694")),"log2 upper");check(lt(D("1.09"),l3[0]),"log3 lower");
  let H=Q(0);for(let j=1;j<=100;j++)H=add(H,Q(1,j));
  let gmin=sub(sub(H,add(mul(Q(6),l2[1]),l25[1])),Q(1,100)),gmax=sub(H,add(mul(Q(6),l2[0]),l25[0]));
  check(lt(D("0.57"),gmin)&&lt(gmax,D("0.583")),"Euler gamma enclosure");
  let x=D("0.583"),sum=Q(1),term=Q(1);for(let j=1;j<=12;j++){term=div(mul(term,x),Q(j));sum=add(sum,term)}let tail=div(div(mul(term,x),Q(13)),sub(Q(1),div(x,Q(14))));check(lt(add(sum,tail),D("1.8")),"exp gamma upper");
  let y=D("0.57");check(lt(D("1.7"),add(add(Q(1),y),div(mul(y,y),Q(2)))),"exp gamma lower");
  let out=[];
  for(let row of [{a:"0.103",beta:"0.50016",lo:"0.49951",T:"3.995892736915833445",f:"0.9265",c:"0.448",b:"0.596"},{a:"0.09",beta:"0.501",lo:"0.49699",T:"3.976232409472232465",f:"0.999599946070689328",c:"0.455",b:"0.61"}]){
    let {a,beta,lo,T,f,c,b}=Object.fromEntries(Object.entries(row).map(([k,v])=>[k,D(v)]));
    check(lt(c,lo)&&lt(beta,b),"high prime range");
    check(lt(mul(Q(4),a),sub(D("0.9999"),beta)),"sigma argument >=4");
    check(!lt(sub(D("1.99999"),mul(Q(3),beta)),lo),"four factor lower exponent");
    check(lt(beta,div(D("1.99999"),Q(3))),"P3 automatically passes");
    let W=mul(sub(f,Q(1,2000)),sub(Q(4),T));
    let K=div(D("3.6"),mul(a,sub(Q(9),mul(Q(8),D("0.694")))));
    let bad=div(mul(add(K,D("0.001")),sub(beta,lo)),mul(Q(4),lo));
    let slack=sub(W,bad);check(lt(D("0.0002"),slack),"slack for all extra errors");
    out.push({a:row.a,beta:row.beta,lower_exponent:row.lo,weighted_lower:show(W),bad_upper_before_measure_error:show(bad),slack:show(slack),margin_after_0_0002:show(sub(slack,D("0.0002")))});
  }
  return {status:"PASS",arithmetic:"exact rational BigInt",conditional_on_pinned_prior_sieve_bounds:true,log_series_terms:80,rows:out};
}
console.log(JSON.stringify(verify(),null,2));
