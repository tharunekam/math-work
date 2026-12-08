"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const {exactClosure}=require("../closure.cjs");
function dependentPrimaries(bits,smallLabels){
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
     if(res%128n===1n)matches.push({word,a:String(a),b:String(b),lower:String(lo),mod1024:Number(res)});
     recurse(a,b,word,next,false);
   }
 }
 recurse(1n,0n,[],possibleR,true);
 return {bits,cutoff:String(cutoff),rMinimum:String(rmin),largestMultiplier:String(bound),smallGenerators:generators.map(String),multipliers:multipliers.length,visited,accepted,depths,filters,matches};
}
function sourcePrimaries(labels,bits){
 const A=(13313n**64n+1n)/2n,B=(39937n**64n+1n)/2n,C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),F=1238926361552897n,P=93461639715357977769163558199606896584051237541638188580280321n,hits=[],counts={A:0,B:0,C:0,F:0,P:0};
 function dyadicOrder(b,q){let x=b%q;for(let k=0;k<=bits;k++){if(x===1n)return k;x=x*x%q}return null}
 for(const txt of labels){const q=BigInt(txt);if(q%128n===1n){counts.A++;counts.B++;if(A%q===0n)hits.push([txt,'A']);if(B%q===0n)hits.push([txt,'B'])}
  if(q%6656n===1n){counts.C++;if(C%q===0n)hits.push([txt,'C'])}
  if(q%16n===1n){counts.F++;const v=dyadicOrder(F,q);if(v!==null&&v>=4)hits.push([txt,'F',v])}
  if(q%512n===1n){counts.P++;const v=dyadicOrder(P,q);if(v!==null&&v>=9)hits.push([txt,'P',v])}
 }
 return {bits,total:labels.length,attempts:counts,hits};
}
const read=s=>JSON.parse(fs.readFileSync(path.join(__dirname,s),"utf8"));
if(require.main===module){const labels=read("../pool-63.json").labels;for(let b=63;b<=72;b++)assert.deepEqual(dependentPrimaries(b,labels),read("affine-"+b+".json"));const cut=69,pool=exactClosure(cut);assert.deepEqual(sourcePrimaries(pool.labels,cut),read("named-69.json"));console.log(cut,pool.labels.length);}
module.exports={dependentPrimaries,sourcePrimaries};
