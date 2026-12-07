"use strict";
const mod=(x,p)=>(x%p+p)%p;
function constraints(p){
 const fibers=new Map(),byLast=Array.from({length:p},()=>[]);
 let count=0,impossible=false;
 for(let a=0;a<p;a++)for(let b=a;b<p;b++)for(let c=b;c<p;c++){
   const key=(a+b+c)%p+p*((a*a+b*b+c*c)%p),prev=fibers.get(key)||[];
   for(const tr of prev){
     const coeff=new Int8Array(p);
     for(const v of [a,b,c])coeff[v]++;
     for(const v of tr)coeff[v]--;
     let k=p-1;while(k>=3&&coeff[k]===0)k--;
     if(k<3)impossible=true;
     else{
       const prior=[];for(let v=3;v<k;v++)if(coeff[v])prior.push([v,coeff[v]]);
       byLast[k].push([coeff[k],prior]);count++;
     }
   }
   prev.push([a,b,c]);fibers.set(key,prev);
 }
 return {byLast,count,impossible};
}
function solve(p,limit=Infinity){
 const {byLast,count,impossible}=constraints(p);
 const f=new Array(p).fill(0),totals={nodes:0,solutions:0,cubic:0,noncubic:0,hist:{},examples:[],complete:true};
 if(impossible)return {p,count,...totals};
 const inv=new Array(p).fill(0);
 for(let a=1;a<p;a++)for(let b=1;b<p;b++)if((a*b)%p===1)inv[a]=b;
 function recurse(k,scaled){
  totals.nodes++;if(totals.nodes>limit){totals.complete=false;return;}
  if(k===p){
    totals.solutions++;const cube=f[3]!==0&&f.every((v,t)=>v===mod(f[3]*inv[6%p]*t*(t-1)*(t-2),p));
    if(cube)totals.cubic++;else totals.noncubic++;
    const bins=new Array(p).fill(0);for(const y of f)bins[y]++;
    const max=Math.max(...bins);totals.hist[max]=(totals.hist[max]||0)+1;
    if(!cube&&totals.examples.length<3)totals.examples.push(f.slice());
    return;
  }
  const excluded=new Uint8Array(p);
  for(const [co,prior] of byLast[k]){
    let s=0;for(const [v,c] of prior)s+=c*f[v];
    excluded[mod(-s*inv[mod(co,p)],p)]=1;
  }
  const upper=scaled?p-1:1;
  for(let x=0;x<=upper&&totals.complete;x++)if(!excluded[x]){
    f[k]=x;recurse(k+1,scaled||x!==0);
  }
 }
 recurse(3,false);
 return {p,count,...totals};
}
function checkConics(p){
  const observed=new Array(p).fill(0),good=new Array(p).fill(0);
  for(let a=0;a<p;a++)for(let b=0;b<p;b++){
    const r=mod(a*a+a*b+b*b,p);observed[r]++;
    if(a&&b&&(a+b)%p)good[r]++;
  }
  const symbol=Array.from({length:p},(_,a)=>a*a%p).includes(mod(-3,p))?1:-1;
  for(let r=1;r<p;r++)if(observed[r]!==p-symbol||!good[r])throw Error("conic count");
  return {p,nonzeroLevels:p-1,minProper:Math.min(...good.slice(1))};
}
function independentFull(p){
 const f=new Uint8Array(p),seen=new Int32Array(p**3),triples=[];
 for(let a=0;a<p;a++)for(let b=a;b<p;b++)for(let c=b;c<p;c++){
   triples.push([a,b,c,(a+b+c)%p+p*((a*a+b*b+c*c)%p)]);
 }
 let total=0,passing=0;
 function loop(i){
   if(i<p){for(let x=0;x<p;x++){f[i]=x;loop(i+1);}return;}
   total++;
   for(const [a,b,c,key] of triples){
     const s=key+p*p*((f[a]+f[b]+f[c])%p);
     if(seen[s]===total)return;seen[s]=total;
   }
   passing++;
 }
 loop(0);
 if(passing!==(p-1)*p**3)throw Error("uncanonicalized direct census");
 return {p,total,passing};
}
function run(){const rows=[solve(5),solve(7),solve(11),solve(13)];
  if(rows.some(r=>!r.complete||r.cubic!==1||r.noncubic))throw Error("incomplete or unexpected census");
  return {rows,uncanonicalized:[5,7].map(independentFull),conics:[11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71].map(checkConics)};
}
console.log(JSON.stringify(run(),null,2));
