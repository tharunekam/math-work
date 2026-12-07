"use strict";
function modPower(base, e, n) {
  let r=1n,b=base%n;
  for(;e;e>>=1n){if(e%2n===1n)r=r*b%n;b=b*b%n;}
  return r;
}
function maybePrime(x) {
  const n=BigInt(x);
  if(n<2n)return false;
  for(const p of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n]) {
    if(n%p===0n)return n===p;
  }
  let d=n-1n,v=0;
  while(d%2n===0n){d/=2n;v++;}
  for(const a of [2n,3n,5n,7n,11n]) {
    let t=modPower(a,d,n);
    if(t===1n||t===n-1n)continue;
    let ok=false;
    for(let j=1;j<v;j++){t=t*t%n;if(t===n-1n){ok=true;break;}}
    if(!ok)return false;
  }
  return true;
}
function halving(pool,t,smin,steps) {
  const L=2**40,H=2**(40+steps),marks=new Set([10321,13313,39937]);
  const eligible=[...new Set([...pool,...marks])].sort((a,b)=>a-b);
  const max=(H+1)/2, products=[1];
  for(const p of eligible) {
    const count=products.length;
    for(let i=0;i<count;i++){
      let m=products[i];
      while(m<=Math.floor(max/p)){
        m*=p;products.push(m);
        if(!marks.has(p))break;
      }
    }
  }
  const primary=new Map(),memo=new Map();
  function survives(q) {if(!memo.has(q))memo.set(q,maybePrime(q));return memo.get(q);}
  let terminals=0,evaluations=0,prefixes=0;
  for(const m of products) {
    if(m<=1||m%3!==1)continue;
    let q=m;
    for(let j=1;j<=steps;j++){
      q=2*q-1;
      if(q>H)break;
      if(j>1 && ((q+1)/2<=L || !survives((q+1)/2)))break;
      if(q<=L || q%(2**(smin+1))!==1)continue;
      terminals++;
      if(!survives(q))continue;
      prefixes++;
      if(primary.has(q))continue;
      const n=BigInt(q),bits=n.toString(2).length;
      let r=t%n, hits=[];
      for(let i=0;i<=bits;i++){
        if(i>=smin && r===n-1n)hits.push(i);
        if(r===1n)break;
        r=r*r%n;
      }
      evaluations++;primary.set(q,hits);
    }
  }
  return {steps,bound:H,totalProducts:products.length,terminals,prefixes,uniqueTested:evaluations,
    hits:[...primary].filter(([q,indices])=>indices.length>0)};
}
const pool=[3967,19423,20641,41281,79873,82561,82567,126943,131071,155383,165133,330271,524287,852031,1048573,1321063,3408127,4194271,6816253,10568671,13632511,16248703,17811901,33554167,35623801,109059967,109060087,169096063,218120191,549613891,1073733343,1352768503,2079833983,2147477503,2147483647,3489922783,3489923071,5091590143,5671551007,6979846141,12759711751,13959692281,17587644511,27919382527,27919384561,33097822063,35175289021,43285741567,55838764543,83753719801,105519261823,109070346367,140689062781,167505342457,281396987503,281401982431,408305664127,446710120447,670029758407,844154094583,893419249663,893420240893,893420305951];
const F=1238926361552897n,P=93461639715357977769163558199606896584051237541638188580280321n,X=10321n;
const cases=[[F,3,3],[F,7,7],[P,8,8],[P,9,9],[X,9,9]];
console.log(JSON.stringify(cases.map(([t,s,h])=>halving(pool,t,s,h)),null,2));
