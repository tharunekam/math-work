"use strict";
const assert=require("node:assert/strict");
function spfTo(N){
 const f=new Uint32Array(N+1);
 for(let i=2;i<=N;i++)if(!f[i]){
  f[i]=i;if(i*i<=N)for(let j=i*i;j<=N;j+=i)if(!f[j])f[j]=i;
 }
 return f;
}
function factors(n,f){const a=[];while(n>1){const p=f[n];a.push(p);while(n%p===0)n/=p;}return a;}
function mobiusDivisors(ps){
 let rows=[[1,1]];for(const p of ps){const next=[];for(const [e,sg] of rows)next.push([e,-sg],[e*p,sg]);rows=next;}return rows;
}
function tables(q){
 const powers=[1];let v=3%q;while(v!==1){powers.push(v);v=3*v%q;}
 const fourth=new Set();for(let a=0;a<q;a++)fourth.add((a*a%q)**2%q);
 const inv=Array(q).fill(0);inv[1]=1;for(let i=2;i<q;i++)inv[i]=(q-Math.floor(q/i)*inv[q%i]%q)%q;
 return {q,powers,order:powers.length,fourth,inv};
}
function residue(mod,m,terms){
 let n=1,d=1;
 for(const [k,sg] of terms){
  const z=(mod.powers[(k*m)%mod.order]+mod.q-1)%mod.q;
  if(!z)throw Error("unexpected vanishing factor");
  if(sg===1)n=n*z%mod.q;else d=d*z%mod.q;
 }
 return n*mod.inv[d]%mod.q;
}
function fourthRootGap(n) {
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/4));
  while(x>0n) {const next=(3n*x+n/(x*x*x))/4n;if(next>=x)break;x=next;}
  assert(x**4n<=n && (x+1n)**4n>n);
  return n-x**4n;
}
function run(limit) {
  const f=spfTo(Math.max(4000,limit)),mods=[];
  for(let q=5;q<=4000;q+=4)if(f[q]===q)mods.push(tables(q));
  let radicals=0,indices=0,tests=0,maxIndex=0,aboveEarlierLimit=0,small=0;
  const unresolved=[],histogram=mods.map(()=>0);
  for(let r=2;r<=limit;r+=2) {
    const ps=factors(r,f);
    if(ps.length<3 || ps.length%2===0 || ps.reduce((a,b)=>a*b,1)!==r)continue;
    radicals++;
    const phi=ps.reduce((a,p)=>a*(p-1),1),terms=mobiusDivisors(ps);
    function examine(v) {
      const d=r*v;
      assert(Number.isSafeInteger(d) && v%4===0 && v<phi);
      indices++;maxIndex=Math.max(maxIndex,d);if(d>200000000)aboveEarlierLimit++;
      let truth=null;
      if(d<1500) {
        let a=1n,b=1n;
        for(const [k,sign] of terms){const u=3n**BigInt(k*v)-1n;if(sign===1)a*=u;else b*=u;}
        assert.equal(a%b,0n);truth=a/b;assert(fourthRootGap(truth-1n)>0n);small++;
      }
      for(let j=0;j<mods.length;j++) {
        const mod=mods[j];if(d%mod.order===0)continue;
        const z=residue(mod,v,terms);tests++;if(truth!==null)assert.equal(z,Number(truth%BigInt(mod.q)));
        if(!mod.fourth.has((z+mod.q-1)%mod.q)){histogram[j]++;return;}
      }
      unresolved.push({r,v,d});
    }
    function enumerate(i,v) {
      if(i===ps.length){examine(v);return;}
      for(let a=v;a<phi;a*=ps[i])enumerate(i+1,a);
    }
    enumerate(0,4);
  }
  assert.equal(histogram.reduce((s,n)=>s+n,0)+unresolved.length,indices);
  return {radicalLimit:limit,radicals,indices,aboveEarlierLimit,maxIndex,modularResidues:tests,
    smallExact:small,unresolved,firstObstructionHistogram:mods.flatMap((q,i)=>histogram[i]?[[q.q,histogram[i]]]:[])};
}
module.exports={run};
if(require.main===module) console.log(JSON.stringify(run(Number(process.argv[2]||1000000)),null,2));
