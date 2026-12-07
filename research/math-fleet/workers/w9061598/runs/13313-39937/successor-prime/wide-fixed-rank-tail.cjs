"use strict";
function makeWideTail(options) {
 const scale=10n**26n,W=1n<<85n,degree=5,marks=(options.rank===6?[10321n,13313n,39937n,1238926361552897n]:[13313n,39937n,1238926361552897n]);
 const rFloor=1n<<48n,P=93461639715357977769163558199606896584051237541638188580280321n;
 const g=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a},frac=(a,b=1n)=>{const z=g(a,b);return[a/z,b/z]},
 add=([a,b],[c,d])=>frac(a*d+b*c,b*d),sub=([a,b],[c,d])=>frac(a*d-b*c,b*d),mul=([a,b],[c,d])=>frac(a*c,b*d),div=([a,b],[c,d])=>frac(a*d,b*c),ceil=(a,b)=>(a+b-1n)/b,scaled=([a,b])=>ceil(scale*a,b);
 const one=[1n,1n],zero=[0n,1n],s=marks.reduce((x,p)=>add(x,frac(1n,p)),zero),gig=add(frac(1n,rFloor),frac(1n,P));
 const mixed=sub(div(gig,mul(sub(sub(one,s),gig),sub(one,s))),gig);
 let pow=one;for(let i=0;i<=degree;i++)pow=mul(pow,s);const tail=add(div(pow,sub(one,s)),mixed);
 const classes=[];
 function build(value,start,depth){classes.push(value);if(depth===degree)return;for(let i=start;i<marks.length;i++)build(value*marks[i],i,depth+1)}
 build(1n,0,0);
 const primes=[];for(let i=2;i<=151;i++)if(primes.every(p=>i%p))primes.push(i);
 const potential=new Map();
 function survives(q){
  const key=String(q);if(potential.has(key))return potential.get(key);
  let yes=q>=3n;
  for(const p of primes)if(BigInt(p)**2n<=q&&q%BigInt(p)===0n){yes=false;break}
  if(yes&&q>151n**2n){let d=q-1n,k=0;while(d%2n===0n){d/=2n;k++}
    for(const base of [2n,3n,5n,7n]){let x=1n,b=base,e=d;while(e){if(e%2n)x=x*b%q;b=b*b%q;e/=2n}
      if(x===1n||x===q-1n)continue;let ok=false;for(let i=1;i<k;i++){x=x*x%q;if(x===q-1n){ok=true;break}}
      if(!ok){yes=false;break}
    }
  }
  potential.set(key,yes);return yes;
 }
 const families=new Map();
 function roots(m){const key=String(m);if(families.has(key))return families.get(key);
  const a=[];for(let x=2n*m;x<=W;x*=2n){const q=x-1n;if(q>=3967n&&q%3n===1n&&survives(q))a.push(q)}
  families.set(key,a);return a;
 }
 const trace=new Map(),geo=q=>ceil(scale*(2n*q-1n),q*(q-1n));
 function path(q,h){const key=String(q)+"/"+h;if(trace.has(key))return trace.get(key);
   let b=geo(q);if(h){let n=geo(62n*q-1n);for(const f of [2n,8n,32n]){const x=f*q-1n;if(survives(x)){const v=path(x,h-1);if(v>n)n=v}}
     b=ceil(scale,q)+n
   }
   trace.set(key,b);return b
 }
 const min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
 function bound(row,minimum){
  const low=BigInt(minimum);let tips=[31n,223n,607n];
  for(const v of row){const q=BigInt(v);tips=[...tips.filter(p=>(q+1n)%p!==0n),q]}
  const alpha=frac(2n*low-1n,low-1n),dyadic=mul(mul(alpha,frac(low+1n,low)),frac(2n,3n));
  let pure=0n;for(const m of classes){for(const q of roots(m))if(q>=low)pure+=path(q,6)}
  const choices=[[1n,[]]];
  for(const p of tips){const n=choices.length;for(let i=0;i<n;i++){const [m,old]=choices[i];if(2n*m*p<=W)choices.push([m*p,[...old,p]])}}
  const best=new Map(),singles=new Map(),offers=new Map(),tipIndex=new Map(tips.map((p,i)=>[p,i]));
  for(const p of tips){const unseen=min(W,2n*p*min(rFloor,marks[0]**BigInt(degree+1))-1n);
    best.set(p,scaled(div(alpha,frac(unseen)))); singles.set(p,best.get(p))}
  for(const [m,old] of choices){if(!old.length)continue;for(const c of classes){if(2n*m*c>W)continue;for(const q of roots(m*c)){if(q<low)continue;const price=path(q,6);
    const mask=old.reduce((a,p)=>a|(1<<tipIndex.get(p)),0);if(old.length===1){if(price>singles.get(old[0]))singles.set(old[0],price)}else if(price>(offers.get(mask)??0n))offers.set(mask,price);
    for(const p of old)if(price>best.get(p))best.set(p,price)
  }}}
  const baseline=[...singles.values()].reduce((x,y)=>x+y,0n),benefits=[];
  if(tips.length>29)throw Error("mask range");
  for(const [mask,val] of offers){
    let used=0n;for(let i=0;i<tips.length;i++)if(mask&(1<<i))used+=singles.get(tips[i]);
    if(val>used)benefits.push([mask,val-used]);
  }
  const memo=new Map();
  function packing(k,avail){
    if(k===benefits.length)return 0n;const key=k+":"+avail;if(memo.has(key))return memo.get(key);
    const [mask,v]=benefits[k];let z=packing(k+1,avail);
    if((mask&avail)===mask){const y=v+packing(k+1,avail^mask);if(y>z)z=y}
    memo.set(key,z);return z;
  }
  const charge=baseline+packing(0,(1<<tips.length)-1);
  let extra=zero;
  for(const [p,minNode] of [[rFloor,BigInt(options.minRRoot)],[P,low]]){
    const a=div(dyadic,frac(p)),b=mul(alpha,frac(4n,3n*max(low,minNode)));
    extra=add(extra,a[0]*b[1]<b[0]*a[1]?a:b)
  }
  const outTail=add(extra,add(mul(alpha,frac(4n*BigInt(classes.length),3n*W)),mul(dyadic,tail)));
  return {upper:pure+charge+scaled(outTail),pure,charge,smooth:scaled(outTail),classes:classes.length}
 }
 function candidates(row,minimum,maximum){
  let tips=[31n,223n,607n];
  for(const v of row){const q=BigInt(v);tips=[...tips.filter(p=>(q+1n)%p!==0n),q]}
  const high=BigInt(maximum),low=BigInt(minimum),choices=[1n],results=new Set();
  for(const p of tips){const n=choices.length;for(let i=0;i<n;i++)if(2n*choices[i]*p<=high+1n)choices.push(choices[i]*p)}
  for(const m of choices)for(const c of classes){if(2n*m*c>high+1n)continue;for(const q of roots(m*c))if(q>=low&&q<=high)results.add(q)}
  return [...results].sort((a,b)=>a<b?-1:a>b?1:0);
 }
 return {bound,candidates};
}
function lowerForPrefix(row,rank){
 let a=4194304n,b=4196191n;
 const powers=[2n**64n,13313n**6n,39937n**6n,...(rank===6?[10321n**4n]:[]),2n**96n,2n**96n,2n**96n,...row.map(BigInt)];
 for(const t of powers){a*=t+1n;b*=t}
 if(b<a)throw Error("nonpositive deficit");
 return ((b-a)*10n**26n)/b
}
module.exports={makeWideTail,lowerForPrefix};
