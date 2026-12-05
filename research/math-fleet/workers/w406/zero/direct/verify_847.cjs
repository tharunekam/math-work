#!/usr/bin/env node
// Compare every explicit price, local congruence, terminal condition and generated
// successor with the integer checks in W114's ZeroThree.lean. Lean separately
// verifies the constructor proof terms in FirstCut847.lean.
"use strict";
const fs = require("node:fs");
const arithmetic = original => {
  const parseList = s => s.split(",").map(x=>x.trim()).filter(Boolean).map(BigInt);
  function table(name) {
    const part = original.split("private def "+name+" : Array ℕ := #[")[1];
    if (!part) throw Error("missing "+name);
    return parseList(part.slice(0,part.indexOf("]")));
  }
  const bins=table("w47FactorBins"), A=table("w47BloomA"), B=table("w47BloomB");
  const PRIM=BigInt(original.match(/private def PRIM : ℕ :=\s*(\d+)/)[1]);
  const P100=1n<<100n, bound128=1n<<128n;
  const metrics={states:0,priced:0,terminal:0,successor_edges:0,unique_composite_queries:0,congruences:0,price_inequalities:0,subsets_visited:0,excluded_factors:0,slow_tests:0};
  const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
  const pow=(b,e,m)=>{let v=1n;while(e){if(e&1n)v=v*b%m;b=b*b%m;e>>=1n}return v};
  const bit=(tab,mod,q)=>{const k=q%mod;return (((tab[Number(k/128n)]||0n)>>(k%128n))&1n)!==0n};
  const memo=new Map();
  function comp(q) {
    if(memo.has(q))return memo.get(q);
    ++metrics.unique_composite_queries;
    let val=q>13n&&[3n,5n,7n,11n,13n].some(p=>q%p===0n);
    if(!val){const g=gcd(q,PRIM*bins[Number(q%251n)]);val=g>1n&&g<q;
      if(!val&&(q<=1n||g===q||(bit(A,32611n,q)&&bit(B,32423n,q)))){
        ++metrics.slow_tests;
        val=q<=1n||(q>499n&&gcd(q,PRIM)!==1n)||(q<bound128&&(q<=499n||q>249001n)&&((q>2n&&pow(2n,q-1n,q)!==1n)||(q>3n&&pow(3n,q-1n,q)!==1n)));
      }}
    memo.set(q,val);return val;
  }
  const min=(x,y)=>x<y?x:y,max=(x,y)=>x>y?x:y;
  function successor(b,D,xs,z) {
    const out=[];if(z<=b+1n)return out;
    function discover(i,p,vs){
      if(i===xs.length){let v=2n*p,d=2n*D;
        for(let fuel=128;fuel>0 && v-1n<z;fuel--){
          if(256n*v-1n<=b){v*=256n;d*=256n;continue}
          const q=v-1n;
          if(q>b && q!==23n && q!==137n && q!==547n && !comp(q))out.unshift([q,d,[q,...vs]]);
          v*=2n;d*=2n;
        }return}
      const f=xs[i];discover(i+1,p,[f,...vs]);if(2n*f*p-1n<z)discover(i+1,p*f,vs);
    }discover(0,1n,[]);return out;
  }
  const den=(z)=>z<=127n?378n:z<=8191n?24570n:z<=131071n?393210n:z<=524287n?1572858n:z<=2147483647n?6442450938n:z<=2305843009213693951n?6917529027641081850n:1856910058928070412348686330n;
  function price(b,D,xs,z,H,M,a){
    const K=6n*xs.reduce((v,k)=>v*k,1n),m2=2n*M,e=den(z),cap=max(2097153n,min(H,6n*z-1n));
    const sum=a.reduce((v,k)=>v+k,0n),lhs=((e*M+8n*cap*M+sum*cap*e)*P100+cap*e*M)*K,rhs=(K-D)*cap*e*M*P100;
    if(z<44n||z>=bound128||H<2n||M<=0n||xs.length!==a.length||D>=K||!a.every(x=>m2<=x*(H-1n))||lhs>=rhs)return "base price";
    const lo=min(b+1n,z),hi=max(z-1n,H);
    function congr(i,p){
      if(i===xs.length){metrics.congruences++;const q=6n*p-1n;return q<lo||hi<q||q%2097152n!==1n||comp(q)}
      const fp=xs[i]*p;return congr(i+1,p)&&(hi<6n*fp-1n||congr(i+1,fp));
    }
    if(!(hi<2097152n&&lo>1n)&&!congr(0,1n))return "congruence";
    function loop(p,s){let v=2n*p;for(let f=128;f>0;f--){const q=v-1n;if(q>H)return true;
      if(q<z){v*=256n*v-1n<z?256n:2n;continue}
      ++metrics.price_inequalities;if(m2<=s*(q-1n))return true;
      if(!comp(q))return false;v*=2n;}return H<v-1n}
    function charges(i,p,s){++metrics.subsets_visited;if(i===xs.length)return p<=1n||loop(p,s);
      const fp=xs[i]*p,sp=a[i]+s;return charges(i+1,p,s)&&(H<2n*fp-1n||m2<=sp*(max(z,2n*fp-1n)-1n)||charges(i+1,fp,sp));}
    if(!charges(0,1n,0n))return "charge";
    return "";
  }
  return {price, successor, metrics, parseList, comp};
};
const verify = (original, certificate) => {
  const {price, successor, metrics, parseList} = arithmetic(original);
  const states=new Map();
  const re=/^theorem valid(\d+) : Valid (\d+) (\d+) (\d+) \[([^\]]*)\]/m;
  const num=/^private theorem node\d+ : nodeTest \d+ \d+ \[[^\]]*\] (\d+) (\d+) (\d+) \[([^\]]*)\]/m;
  for(const part of certificate.split(/^-- State \d+\s*$/m).slice(1)){
    const [,id,l,b,d,list]=part.match(re),xs=parseList(list),D=BigInt(d),lower=BigInt(b),level=Number(l);
    if(states.has(+id))throw Error("duplicate state");
    const args=[lower,D,xs],key=(level,args)=>[level,...args].join("/");
    const row=part.match(num);
    if(!row){if(6n*xs.reduce((v,x)=>v*x,1n)>D)throw Error("terminal "+id);metrics.terminal++}
    else{
      const [,z,h,m,alist]=row,cut=BigInt(z),result=price(lower,D,xs,cut,BigInt(h),BigInt(m),parseList(alist));
      if(result)throw Error(id+" failed "+result);
      const target=successor(lower,D,xs,cut), ids=Array.from(part.matchAll(/head => exact valid(\d+)/g),g=>Number(g[1]));
      if(target.length!==ids.length || target.some((v,j)=>states.get(ids[j])!==key(level-1,v)))throw Error("successor mismatch for "+id);
      metrics.successor_edges+=target.length;metrics.priced++;
    }
    states.set(+id,key(level,args));metrics.states++;
  }
  if(states.get(0)!=="39/6007/35184372088832/6007,113,103,43,1951"||metrics.states!==847||metrics.successor_edges!==846)throw Error("incomplete root");
  delete metrics.excluded_factors;return metrics
};
module.exports = {arithmetic, verify};
if (require.main === module) {
  if (process.argv.length !== 4) throw Error("usage: node verify_847.cjs <ZeroThree.lean> <FirstCut847.lean>");
  const [original, certificate] = process.argv.slice(2).map(p => fs.readFileSync(p, "utf8"));
  console.log(JSON.stringify(verify(original, certificate), null, 2));
}
