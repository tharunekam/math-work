"use strict";
const mod=(x,p)=>(x%p+p)%p;
function check(x,m){if(!x)throw Error(m);}
function box(lows,highs,callback){
  const v=Array(lows.length).fill(0);
  function fill(i){if(i===v.length){callback(v);return;}for(v[i]=lows[i];v[i]<=highs[i];v[i]++)fill(i+1);}
  fill(0);
}
function example(p,basis,sides){
  const n=basis.length,zero=Array(n).fill(0);
  const at=a=>mod(a.reduce((s,x,i)=>s+x*basis[i],0),p);
  const bound=sides.map(l=>l-1);
  // Enumerate the whole required bounded kernel, not just the tested walks.
  let properTests=0;
  box(bound.map(x=>-6*x),bound.map(x=>6*x),a=>{
    check(at(a)!==0||a.every(x=>x===0),'bounded digit kernel');properTests++;
  });
  const coords=new Map();
  box(bound.map(x=>-2*x),bound.map(x=>2*x),a=>{
    const d=at(a);check(!coords.has(d),'ambiguous difference');coords.set(d,a.slice());
  });
  const w=new Map();
  box(zero,bound,a=>{w.set(at(a),a.reduce((k,x,i)=>k*(1+Math.min(x,bound[i]-x)),1));});
  const shifted=(d)=>{
    const support=new Set([...w.keys(),...Array.from(w.keys(),x=>mod(x-d,p))]);
    let e=0;for(const x of support)e+=Math.abs((w.get(x)||0)-(w.get(mod(x+d,p))||0));return e;
  };
  const one=basis.map(shifted);let accepted=0,nonzero=0,multipleVariations=0;
  for(const [d,c] of coords)for(const J of [2,3,4,5,8,12]){
    if(!Array.from({length:J},(_,k)=>coords.has(mod((k+1)*d,p))).every(Boolean))continue;
    for(let k=0;k<=J;k++){
      const co=coords.get(mod(k*d,p));check(co.every((t,i)=>t===k*c[i]),'false coordinate unfolding');
    }
    check(c.every((t,i)=>J*Math.abs(t)<=2*bound[i]),'failed shrink');
    const variation=shifted(d),limit=c.reduce((sum,t,i)=>sum+Math.abs(t)*one[i],0);
    check(variation<=limit,'directional variation');accepted++;
    if(d!==0)nonzero++;
    if(c.filter(x=>x!==0).length>1&&variation>0)multipleVariations++;
  }
  return {p,basis,sides,boundedKernelTests:properTests,admittedWalks:accepted,nonzeroWalks:nonzero,mixedDirectionalVariation:multipleVariations};
}
function e(L,n){let a=[1n];for(let k=0;k<n;k++){const b=Array(a.length+L-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<L;j++)b[i+j]+=a[i];a=b;}return a.reduce((x,y)=>x+y*y,0n);}
const L=8,radix=128n,E3=e(L,3),E8=e(L,8),E12=e(L,12),num=E3*E12*BigInt(L)**2n,den=E8**2n;
check(num*4n>den*5n,'no exponential growth');
const ranks=[127,521,1279].map(power=>{
  const p=(1n<<BigInt(power))-1n,d=Math.floor((power-1)/7),sum=(radix**BigInt(d)-1n)/(radix-1n);
  check(12n*BigInt(L-1)*sum<p && 12*(L-1)<Number(radix),'spectral carry');
  return {mersenneExponent:power,rank:d,weightedDensityBinaryCost:power-3*d,
    spectralRatioIntegerPart:(num**BigInt(d)/den**BigInt(d)).toString()};
});
const cases=[example(257,[1],[8]),example(1009,[1,29],[4,4]),example(65537,[1,31,961],[5,5,5])];
const receipt={cases,ranks,allChecksPassed:true};
if(typeof module!=='undefined')console.log(JSON.stringify(receipt,null,2));
