"use strict";
function exactUnitProfiles(row, marking){
  const n=row.length,colors=Array.from({length:4},()=>[]),sums=new Map();
  for(let i=0;i<n;i++)colors[marking[i]].push(i);
  for(const a of colors[0])for(const b of colors[1])for(const c of colors[2])for(const d of colors[3]){
    const v=[a,b,c,d],s=v.reduce((z,i)=>z+row[i],0);
    if(!sums.has(s))sums.set(s,[]);
    sums.get(s).push(v);
  }
  const eq=[],gcd=(a,b)=>b?gcd(b,a%b):a;let denominator=1;
  for(const ws of sums.values()){
    denominator=denominator/gcd(denominator,ws.length)*ws.length;
    if(ws.length>n)throw Error("B3 fibre count");
    for(let i=0;i<ws.length;i++)for(let j=0;j<i;j++){
      const v=ws[i],w=ws[j],sites=v.concat(w);
      if(new Set(sites).size!==8)throw Error("not disjoint");
      const e={v,w,m:sites.reduce((m,t)=>m|(1<<t),0),length:ws.length,h:[]};
      for(let t=0;t<n;t++)e.h.push(v.filter(a=>a>=t).length-w.filter(a=>a>=t).length);
      eq.push(e);
    }
  }
  let both=0,disjoint=0,total=0;
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
    const a=eq.filter(e=>Math.abs(e.h[i])===1&&e.h[j]===0);
    const b=eq.filter(e=>e.h[i]===0&&Math.abs(e.h[j])===1);
    both+=Number(a.length>0&&b.length>0);
    disjoint+=Number(a.some(x=>b.some(y=>!(x.m&y.m))));
    total+=a.length+b.length;
    let quadratic=0,phase=0;
    for(const e of eq){
      const d=e.h[i]-2*e.h[j];
      quadratic+=denominator/e.length*d*d;
      phase+=denominator/e.length*(Math.abs(d)%2)*4;
    }
    if(n*quadratic<denominator*(a.length+4*b.length))throw Error("covariance comparison");
    if(n*phase<4*denominator*a.length)throw Error("mod-two phase comparison");
  }
  return {sites:n,rainbow_words:[...sums.values()].reduce((a,v)=>a+v.length,0),equal_pairs:eq.length,
    tested_pairs:n*(n-1)/2,both_direct_units:both,globally_disjoint_units:disjoint,
    total_direct_basis_comparisons:total,conditional_variance_integer_denominator:denominator,
    quadratic_and_binary_phase_checks:"passed at every pair"};
}
if(typeof module!=="undefined"&&require.main===module){
  const fs=require("fs"),path=require("path"),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,"..","receipts",n),"utf8"));
  const row=read("self-chart-radix-rigidity.json").row,colors=read("rainbow-rank-cut-carries.json").marking;
  console.log(JSON.stringify({original:exactUnitProfiles(row,colors),
    separated:exactUnitProfiles(row.map((x,i)=>i<12?x:x+5*row.at(-1)+1),colors)},null,2));
}
