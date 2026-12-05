'use strict';
const {search}=require('./finite-cover.js');
// Exact BigInt Fibonacci arithmetic, integer factorization, and Lucas replay.
const generateBig = (heightString,parity,F,returnAudit=false)=>{
 const H=BigInt(heightString);if(H<10n||H>9200000000000000000n||![0,1].includes(parity)||F<1)throw Error("invalid");
 const cmp=(a,b)=>a===b?0:a<b?-1:1;
 const fib=[1n,2n];while(fib.at(-1)<H)fib.push(fib.at(-1)+fib.at(-2));
 const shifts0=new Set();for(const s of fib)for(const t of fib){const n=s+t*t;if(n<=H&&((s|t)&1n)&&Number(n&1n)!==parity)shifts0.add(n)}
 const shifts=[...shifts0].sort(cmp),n=shifts.length,diffs=new Set();
 for(let i=0;i<n;i++)for(let j=i+1;j<n&&Math.floor(i*F/n)===Math.floor(j*F/n);j++){let x=shifts[j]-shifts[i];diffs.add(x/(x&-x))}
 function gcd(a,b){while(b){const r=a%b;a=b;b=r}return a}
 function pow(a,n,m){let r=1n;while(n){if(n&1n)r=r*a%m;n>>=1n;a=a*a%m}return r}
 function probable(x){if(x<2n)return false;if(x===2n)return true;if(x%2n===0n)return false;let d=x-1n,j=0;while(!(d&1n)){j++;d>>=1n}for(let a of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n]){if(a%x===0n)continue;let r=pow(a,d,x);if(r===1n||r===x-1n)continue;let good=false;for(let k=1;k<j;k++){r=r*r%x;if(r===x-1n){good=true;break}}if(!good)return false}return true}
 function split(x){for(let c=1n;;c++){const step=n=>(n*n+c)%x;let y=2n,r=1,g=1n,a=0n,last=0n;while(g===1n&&r<(1<<22)){a=y;for(let i=0;i<r;i++)y=step(y);for(let k=0;k<r&&g===1n;k+=64){let prod=1n;last=y;for(let i=0;i<Math.min(64,r-k);i++){y=step(y);prod=prod*(a>y?a-y:y-a)%x}g=gcd(prod,x)}r*=2}if(g===x)do{last=step(last);g=gcd(a>last?a-last:last-a,x)}while(g===1n);if(g>1n&&g<x)return g}}
 const sp=[];for(let q=2;q<=1300;q++)if(!sp.some(p=>q%Number(p)===0))sp.push(BigInt(q));
 function factor(x,add){for(const p of sp){if(p*p>x)break;if(x%p===0n){add(p);while(x%p===0n)x/=p}}function rec(y){if(y===1n)return;if(y<1301n*1301n||probable(y)){add(y);return}const k=split(y);rec(k);rec(y/k)}rec(x)}
 const found=new Set;for(const d of diffs)factor(d,p=>found.add(p));
 if(returnAudit){
   const certified=new Set([2n]);let checks=0,maxBase=0;
   function prove(p){if(certified.has(p))return;const factors=new Set();factor(p-1n,q=>factors.add(q));let rem=p-1n;for(const q of factors){prove(q);while(rem%q===0n)rem/=q;let ok=false;for(let a=2n;a<=160n;a++){if(pow(a,p-1n,p)===1n&&gcd((pow(a,(p-1n)/q,p)+p-1n)%p,p)===1n){ok=true;maxBase=Math.max(maxBase,Number(a));break}}if(!ok)throw Error("uncertified "+p);checks++}if(rem!==1n)throw Error("missing factor");certified.add(p)}
   for(const p of found)prove(p);
   return {height:heightString,parity,F,n,distinct_odd_differences:diffs.size,prime_candidates:found.size,certified:certified.size,conditions:checks,maxBase};
 }
 const classes=[];for(const q of [...found].sort(cmp)){
  if(q<3n)continue;
  const groups=new Map();for(let i=0;i<n;i++){const r=shifts[i]%q;let g=groups.get(r);if(g)g.push(i);else groups.set(r,[i])}
  const retained=[...groups.values()].filter(v=>v.length>F).sort((a,b)=>b.length-a.length);
  if(retained.length){if(q>BigInt(Number.MAX_SAFE_INTEGER))throw Error("retained prime too large for numeric ID "+q);classes.push([Number(q),retained])}
 }
 return {height:heightString,parity,F,n,classes,ndiffs:diffs.size,ncandidates:found.size,largest:String(shifts.at(-1))};
};
module.exports={generateBig};
if(require.main===module) {
    const [mode,height,parityArg,budgetArg,threeArg,fiveArg]=process.argv.slice(2);
    const parity=Number(parityArg),budget=Number(budgetArg),three=Number(threeArg),five=Number(fiveArg);
    if(mode==='certify') {
        console.log(JSON.stringify(generateBig(height,parity,4,true)));
    } else if(mode==='partition') {
        if(!Number.isInteger(budget)||budget<1||budget>40||!Number.isInteger(three)||three< -1||three>2||!Number.isInteger(five)||five< -1||five>4)throw Error('Invalid partition');
        const data=generateBig(height,parity,4);
        const result=search(data,budget,[0,0,0],[[3,three],[5,five]],'deep');
        console.log(JSON.stringify({height,parity,budget,three,five,shifts:data.n,retained:data.classes.length,...result}));
    } else throw Error('Use certify HEIGHT PARITY or partition HEIGHT PARITY BUDGET THREE FIVE');
}
