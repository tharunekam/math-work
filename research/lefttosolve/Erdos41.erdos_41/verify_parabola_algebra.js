"use strict";
// Run from the problem directory using node verify_parabola_algebra.js.
function check(rows) {
  function need(x,s) {if(!x)throw new Error(s);}
  function bezout(a,b) {
    if(b===0n)return [a<0n?-a:a,a<0n?-1n:1n,0n];
    const [g,x,y]=bezout(b,a%b);return [g,y,x-(a/b)*y];
  }
  const reports=[];
  for(const ledger of rows.cases) {
    const a=ledger.row.map(BigInt), n=a.length, cert=ledger.integral_certificate;
    const rel=cert.relations.map(r=>r.map(BigInt)), slope=cert.slope.map(BigInt);
    need(slope.reduce((s,x)=>s+x,0n)===0n,"slope degree");
    need(slope.reduce((s,x,i)=>s+x*a[i],0n)===1n,"slope physical value");
    for(let j=0;j<rel.length;j++){
      const [p,m]=ledger.certificates[0].multisets[j];
      const actual=Array(n).fill(0n);
      for(const i of p)actual[i]++; for(const i of m)actual[i]--;
      need(p.length===4&&m.length===4&&actual.every((x,i)=>x===rel[j][i]),"genuine quadruples");
      need(rel[j].reduce((s,x,i)=>s+x*a[i],0n)===0n,"physical equality");
    }
    for(let i=1;i<n;i++)for(let j=0;j<n;j++){
      const target=BigInt(Number(i===j)-Number(j===0))-a[i]*slope[j];
      need(cert.weights[i-1].reduce((s,x,k)=>s+BigInt(x)*rel[k][j],0n)===target,"integral affine basis");
    }
    const c=slope.reduce((s,x,i)=>s+x*a[i]*a[i],0n), d=a.map(x=>x*(x-c));
    let g=0n,w=[];
    for(const x of d){const [h,u,v]=bezout(g,x);w=w.map(y=>u*y);w.push(v);g=h;}
    need(g===2n&&w.reduce((s,x,i)=>s+x*d[i],0n)===2n,"parabola relation gcd");
    const raw=rel.map(r=>r.reduce((s,x,i)=>s+x*a[i]*a[i],0n));
    need(raw.reduce((s,x)=>bezout(s,x)[0],0n)===2n,"independent raw comparison gcd");
    const parity=[0,0];for(const x of a)parity[Number(x%2n)]++;
    reports.push({rank:n,c:String(c),squareDefectGcd:String(g),fourRelationCount:rel.length,
      bezoutCoefficients:w.map(String),paritySizes:parity,
      collapsedUnorderedPairs:parity.reduce((s,l)=>s+l*(l-1)/2,0)});
  }
  return reports;
}
if(typeof require!=="undefined"&&require.main===module){
  console.log(JSON.stringify(check(require("./receipts/physical-four-relation-lattices.json")),null,2));
}
