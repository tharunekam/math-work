'use strict';
const seedPairs=[[4,27],[47,274]];
const moduli=[16,128,512,27,81,25,49,121,169,17,19,23,29,31,37,41,43,47,53];
function orbit(seed,m) {
  const [a,b]=seed.map(x=>x%m);let t=a,s=b;const rows=[];
  do {rows.push([t,s]);[t,s]=[(1057*t+184*s+736)%m,(6072*t+1057*s+4232)%m]} while(t!==a||s!==b);
  return rows;
}
function classes(m,seed){
  const phases=orbit(seed,2*m), squares=new Set(Array.from({length:m},(_,i)=>i*i%m));
  const possible=Array.from({length:16},()=>[]);
  for(const [idx,[t,s]] of phases.entries()){
    const b=(12*t+7)%m,c=(12*t*t+19*t+8)%m,A=(b*c)%m;
    const roots=[(m-b)%m,(m-c)%m,(m-A)%m];
    const diff=(a,b)=>(a-b+m)%m;
    const marks=[0,4*t+1,(21*t+13+3*s)/2].map(a=>roots.map(r=>diff(A*a%m,r)));
    const torsion=[diff(roots[0],roots[1])*diff(roots[0],roots[2])%m,diff(roots[0],roots[1]),diff(roots[0],roots[2])];
    const target=Array.from({length:m},(_,x)=>roots.map(r=>diff(A*x%m,r)));
    for(let code=0;code<16;code++){
      const d=roots.map((_,k)=>[...marks,torsion].reduce((n,v,j)=>code&(1<<j)?n*v[k]%m:n,1));
      if(target.some(w=>w.every((a,k)=>squares.has(a*d[k]%m))))possible[code].push(idx)
    }
  }
  return {period:phases.length,possible};
}
function gcd(a,b){return b?gcd(b,a%b):a}
function results(){
  return seedPairs.map(seed=>{
    const tables=moduli.map(m=>({m,...classes(m,seed)}));
    return {seed,byClass:Array.from({length:16},(_,code)=>{
      let period=1,seen=[0],used=[];
      const tests=tables.filter(r=>r.possible[code].length<r.period).sort((a,b)=>a.possible[code].length/a.period-b.possible[code].length/b.period);
      for(const row of tests){
        const M=period/gcd(period,row.period)*row.period;
        if(M>150000)continue;
        const old=new Set(seen), allowed=new Set(row.possible[code]);seen=[];
        for(let j=0;j<M;j++)if(old.has(j%period)&&allowed.has(j%row.period))seen.push(j);
        period=M;used.push(row.m);if(!seen.length)break;
      }
      return {code,possible:seen.length>0,period,phases:seen.length,moduli:used};
    })};
  })
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(results(),null,2));
