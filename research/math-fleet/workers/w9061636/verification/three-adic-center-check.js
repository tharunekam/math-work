const plus=([a,b],[c,d])=>[a+c,b+d];
const mul=([a,b],[c,d])=>[a*c+b*d,a*d+b*c-b*d];
const ell=(a)=>[a,0n];
const s=(m,v)=>v.map(x=>m*x);
const pow=(v,n)=>Array.from({length:n}).reduce(z=>mul(z,v),ell(1n));
const eq=(a,b)=>a.every((x,i)=>x===b[i]);
const mod=(a,m)=>(a%m+m)%m;
const show=(c,m)=>{if(!c)throw Error(m)};
function main(){
 let exact=0,registered=0,good=0,wild=0,mod9=0;
 for (const e of [-1n,1n]) for(let k=-36n;k<=36n;k++) for(let y=-36n;y<=36n;y++) for(const w of [[0n,1n],[-1n,-1n]]){
  const x=e*(1n+3n*k), unit=plus(ell(1n),w), ctr=s(-e,unit);
  const fv=[pow(ctr,6),s(10n*x,pow(ctr,3)),s(12n*y,ctr),ell(5n*x*x)].reduce(plus);
  const b=plus(ell(5n*k*k),s(-(2n+7n*k+e*y),unit));
  const val=plus(s(3n*(2n+k-e*y),unit),s(9n,b));
  show(eq(fv,val),"quadratic-ring identity");
  show(eq(mul(w,unit),ell(1n)),"unit inverse");
  const test=fv.every(t=>t%9n===0n);
  show(test===((2n+k-e*y)%3n===0n),"quadratic-ring divisibility");
  exact++;
  if(y%3n===0n||(x**5n+y**3n)%3n===0n)continue;
  show((mod(x**5n,9n)===mod(4n*y**3n,9n))===test,"registered mod-nine criterion");
  mod9++;
  if(![11n,21n].includes(mod(y**4n,25n)))continue;
  registered++;if(test)good++;else wild++;
 }
 console.log(JSON.stringify({signed_quadratic_center_tests:exact,registered_coprime_mod9_tests:mod9,also_satisfying_mod25:registered,centers_divisible_by_9:good,centers_not_divisible_by_9:wild,all_passed:true}));
}
main();
