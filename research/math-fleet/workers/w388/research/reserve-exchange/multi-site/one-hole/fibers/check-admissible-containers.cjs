'use strict';
// Exhaustive finite tests of the progression bound and admissible-set containers.
function primes(top) {
  const values=[];
  for(let p=2;p<=top;p++){let ok=true;for(let d=2;d*d<=p;d++)if(p%d===0){ok=false;break;}if(ok)values.push(p);}
  return values;
}
function wheel(y) {
  const small=primes(y),Q=small.reduce((a,p)=>a*p,1);
  const unit=Array.from({length:Q},(_,i)=>small.every(p=>i%p));
  let longest=0,streak=0;
  for(let i=0;i<2*Q;i++) {streak=unit[i%Q]?0:streak+1;longest=Math.max(longest,streak);}
  return {Q,unit,Y:longest};
}
function progressions(y) {
  const {Q,unit,Y}=wheel(y),H=Q*Y,large=primes(H).filter(p=>p>Q);
  let tests=0,noncardinal=0,minSlack=null;
  for(let start=0;start<Q;start++){
    const sites=[];for(let i=0;i<H;i++)if(unit[(start+i)%Q])sites.push(i);
    for(const p of large){
      const occupied=new Set(sites.map(i=>i%p)).size;
      const missing=p-occupied,required=Math.floor(p/Q);
      if(missing<required)throw Error('missing progression');
      if(p<=sites.length)noncardinal++;
      minSlack=minSlack===null?missing-required:Math.min(minSlack,missing-required);tests++;
    }
  }
  return {y,Q,Y,H,primesTested:large.length,phasePrimePairs:tests,primeAtMostStockSize:noncardinal,minSlack};
}
function layers(H) {
  const ps=primes(H), classes=new Map();
  let total=0;
  // Every nonempty admissible set is entirely in exactly one parity class.
  const accepted=new Set([0]);
  for(let parity=0;parity<2;parity++){
    const xs=[];for(let i=parity;i<H;i+=2)xs.push(i);
    for(let m=1;m<2**xs.length;m++){
      const sites=xs.filter((_,i)=>m>>i&1),k=sites.length;
      if(ps.some(p=>p<=k&&new Set(sites.map(x=>x%p)).size===p))continue;
      const mask=sites.reduce((b,i)=>b+2**i,0);accepted.add(mask);
    }
  }
  let K=0,maximal=0;
  for(const mask of accepted){
    let bits=0;for(let n=mask;n;n&=n-1)bits++;
    classes.set(bits,(classes.get(bits)||0)+1);K=Math.max(K,bits);total++;
    let extension=false;for(let i=0;i<H;i++)if(!(mask>>i&1)&&accepted.has(mask+2**i)){extension=true;break;}
    if(!extension)maximal++;
  }
  const choices=[2,3,5,7].map(y=>{const w=wheel(y);return Math.max(w.Q,Math.ceil(H/w.Y));});
  const cutoff=Math.min(H,...choices),den=primes(cutoff).reduce((a,p)=>a*BigInt(p),1n);
  let binom=1n;
  for(let d=0;d<=K;d++){const n=BigInt(classes.get(d));if(n<binom||n>den*binom)throw Error('bad layer');binom=binom*BigInt(K-d)/BigInt(d+1);}
  if(BigInt(maximal)>den)throw Error('too many maximal sets');
  return {H,K,total,maximal,cutoff,counts:Array.from({length:K+1},(_,d)=>classes.get(d))};
}
function run(){return {progressions:[3,5,7].map(progressions),layers:Array.from({length:23},(_,i)=>layers(i+2))};}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));
