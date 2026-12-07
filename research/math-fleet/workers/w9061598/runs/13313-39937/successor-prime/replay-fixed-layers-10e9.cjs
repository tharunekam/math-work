"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const bases=[13313n,39937n];
const layers=bases.map(p=>(p**64n+1n)/2n);
function direct(maximum) {
 const count=Math.floor((maximum-1)/128),hits=[];
 for(let k=1;k<=count;k++){
   const q=BigInt(128*k+1);
   for(let i=0;i<bases.length;i++)if(layers[i]%q===0n)hits.push({base:String(bases[i]),q:String(q)});
 }
 return {method:"direct cofactor division",maximum,count,divisions:2*count,hits};
}
function independent(maximum,limit=5000) {
 const count=Math.floor((maximum-1)/128),small=new Uint8Array(limit+1),pr=[];
 function inverse(a,p){let x=0,u=1,y=p,r=a%p;while(r){const z=Math.floor(y/r);[y,r]=[r,y-z*r];[x,u]=[u,x-z*u]}return (x%p+p)%p}
 for(let p=3;p<=limit;p+=2){if(small[p])continue;for(let n=p*p;n<=limit;n+=2*p)small[n]=1;
   pr.push([p,(p-inverse(128,p))%p]);}
 const hits=[];let tests=0;
 for(let start=1;start<=count;start+=2**19){
   const stop=Math.min(count,start+2**19-1),omit=new Uint8Array(stop-start+1);
   for(const [p,k] of pr){for(let i=(k-start%p+p)%p;i<omit.length;i+=p)
     if(128*(i+start)+1!==p)omit[i]=1;}
   for(let i=0;i<omit.length;i++){if(omit[i])continue;tests++;const q=BigInt(128*(i+start)+1);
     for(const b of bases){let z=b%q;for(let j=0;j<6;j++)z=z*z%q;if(z===q-1n)hits.push({base:String(b),q:String(q)});}
   }
 }
 return {method:"independent 128-step sieve and six modular squarings",maximum,count,smallPrimeLimit:limit,possibleModuli:tests,layerTests:2*tests,hits};
}

const ref=JSON.parse(fs.readFileSync(path.join(__dirname,"fixed-layers-10e9.json"),"utf8"));
for(const [method,expected] of [[direct,ref.direct],[independent,ref.modular]]){const {elapsedMs,...record}=expected;assert.deepEqual(method(ref.lowerPrimeBound),record);console.log(record.method,record.count,"indices,",record.hits.length,"hits");}
