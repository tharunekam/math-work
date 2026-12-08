"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
function order16Words(bits,smallLabels){
 const cutoff=(1n<<BigInt(bits))-1n,rmin=22169901989008385n,bound=(cutoff+1n)/rmin;
 if(bound>=rmin||cutoff>=rmin*rmin)throw Error('new multiple-r regime');
 const roots=[223n,607n,13313n,39937n,...smallLabels.map(BigInt)].filter(p=>p<=bound);
 const generators=[...new Set([2n,...roots])].sort((a,b)=>a<b?-1:1);
 const prods=new Set(['1']);for(const t of generators){const old=[...prods].map(BigInt);for(const m of old)for(let y=m*t;y<=bound;y*=t)prods.add(String(y))}
 const multipliers=[...prods].map(BigInt).filter(t=>!(t&1n)&&t>=2n).sort((a,b)=>a<b?-1:1);
 const primes=[];for(let j=2;j<=251;j++)if(primes.every(p=>j%p))primes.push(j);
 const possibleR=primes.map(p=>Array.from({length:p-1},(_,j)=>j+1).filter(j=>39936%p||j===13313%p));
 const matches=[],depths={},filters={};let visited=0,accepted=0;
 function recurse(A,B,path,states,initial){
   for(const j of multipliers){const a=j*A,b=j*B+1n,lo=a*rmin-b;if(lo>=cutoff)break;
     if(j%3n!==(initial?1n:2n))continue;visited++;
     const next=[];let bad=null;
     for(let k=0;k<primes.length;k++){const p=primes[k],aa=Number(a%BigInt(p)),bb=Number(b%BigInt(p)),statesP=states[k].filter(x=>(aa*x-bb)%p!==0);if(!statesP.length){bad=p;break}next.push(statesP)}
     if(bad!==null){filters[bad]=(filters[bad]||0)+1;continue}
     accepted++;const word=[...path,String(j)],res=(((a*13313n-b)%1024n)+1024n)%1024n;depths[word.length]=(depths[word.length]||0)+1;
     if(res%16n===1n)matches.push({word,a:String(a),b:String(b),lower:String(lo),mod1024:Number(res),small:next.map((s,j)=>[primes[j],s])});
     recurse(a,b,word,next,false);
   }
 }
 recurse(1n,0n,[],possibleR,true);
 return {bits,cutoff:String(cutoff),rMinimum:String(rmin),largestMultiplier:String(bound),smallGenerators:generators.map(String),multipliers:multipliers.length,visited,accepted,depths,filters,matches};
}
function bounded(u,ps){const groups=[...new Set(u.matches.map(x=>x.word[0]))];let max=0,example=null,n=0;const base=ps.map(p=>Array.from({length:p-1},(_,i)=>i+1));function rec(k,ls,word){if(k===ps.length){n++;let gs=[...new Set(ls.map(x=>x.word[0]))];if(gs.length>max){max=gs.length;example=[word,gs]};return}for(const h of base[k])rec(k+1,ls.filter(x=>x.small.find(t=>t[0]===ps[k])[1].includes(h)),[...word,h])}rec(0,u.matches,[]);return {bits:u.bits,primes:ps,wordCount:u.matches.length,roots:groups,upper:max,example,assignments:n}}
if(require.main===module){
const read=p=>JSON.parse(fs.readFileSync(path.join(__dirname,p),"utf8"));
const labels=read("../pool-63.json").labels;
const bounds=[];for(let b=63;b<=69;b++)bounds.push(bounded(order16Words(b,labels),[5,7,11,17]));
assert.deepEqual(bounds,read("F-upper-69.json"));
const words=order16Words(69,labels).matches.filter(x=>x.mod1024%128===1);
assert.deepEqual(words.map(x=>[x.word[0],x.mod1024,Number((BigInt(x.a)*13313n-BigInt(x.b))%6656n),x.small.find(t=>t[0]===5)[1]]),[["64",897,3969,[3]],["64",769,1281,[3]],["256",897,2945,[2]]]);
assert.equal(order16Words(66,labels).matches.filter(x=>x.mod1024%128===1).length,0);
assert((1238926361552897n**8n+1n)/2n>2n**400n);
console.log(JSON.stringify({height66:7,height69:6,FmaxLow69:bounds.at(-1).upper}));
}
module.exports={order16Words,bounded};
