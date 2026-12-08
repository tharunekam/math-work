'use strict';
const p=29n;
function rem(a,m) {return m===0n?a:(a%m+m)%m;}
function product(u,v,m=0n) {
  const f=Array(5).fill(0n);
  for(let i=0;i<3;i++)for(let j=0;j<3;j++)f[i+j]+=u[i]*v[j];
  for(let i=4;i>=3;i--){f[i-3]+=18n*f[i];f[i-2]-=3n*f[i];}
  return f.slice(0,3).map(a=>rem(a,m));
}
function power(u,n,m) {
  let x=[1n,0n,0n];for(;n>0n;n>>=1n){if(n%2n)x=product(x,u,m);u=product(u,u,m);}
  return x;
}
function audit() {
  const small=[-71n,7n,11n],large=[9577n,2675n,1193n];
  if(String(product(small,large))!=='1,0,0')throw Error('inverse');
  const rows=[];let all=0;
  for(const unit of [small,large]){
    const d0=power(unit,24n,0n);d0[0]--;
    if(d0.some(x=>x%p!==0n))throw Error('base divisibility');
    const digit=d0.map(x=>rem(x/p,p)),ordinary=[];
    for(let r=0n;r<24n;r++)ordinary.push(Number(power(unit,r,p)[2]));
    if(ordinary[0]!==0||ordinary.slice(1).some(x=>x===0))throw Error('first period');
    let stride=29n,inner=power(unit,24n,29n**65n),zero=[1n,0n,0n];
    for(let k=0;k<64;k++,stride*=29n){
      const mod=29n*stride;
      for(const t of [1n,2n,28n,29n,30n,83n,709n,927543718311n]){
        const a=power(inner,t,mod).map((x,i)=>rem(x-zero[i],mod));
        if(!a.every((v,i)=>v===rem(stride*t*digit[i],mod)))throw Error('wrong digit '+[k,t]);
        all++;
      }
      inner=power(inner,29n,29n**65n);
    }
    rows.push({unit:unit.map(String),mod29_quadratic_coordinates:ordinary,first_digit_mod29:digit.map(Number)});
  }
  return {ring:'Z[t]/(t^3+3t-18)',rows,tests:all,highest_checked_29_adic_derivative_order:64};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(audit(),null,2));
