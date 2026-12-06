"use strict";
function decodePacket(p){
 const span=2**(p.N-p.B),cases=[],cword=new Map(),first=new Map();
 const encode=c=>c===1?"+":c===-1?"-":"0";
 const prefix=p.heldOutput.slice(1).map(encode).join("");
 for(const g of p.groups){
   for(const c of g.c)if(!cword.has(c))cword.set(c,prefix+c);
   for(const f of g.f){
     if(!first.has(f)){const tail=(f%span).toString(2).padStart(p.N-p.B,"0").replaceAll("0","+").replaceAll("1","-");
       first.set(f,p.firstPrefixInventory[Math.floor(f/span)]+tail);}
     for(const c of g.c)cases.push([f,c]);
   }
 }
 return {cases,cword,first};
}
function ghostCache(words,sites,p=1000003){
 const M=sites[sites.length-1],texts=[...new Set([...words.values()].map(w=>w.slice(0,M)))].sort();
 const a=new Int8Array(M+1),g=new Int32Array(M+1),byWord=new Map(),out=new Map();
 a[0]=1;let before="";
 for(const word of texts){
   let j=0;while(j<word.length&&word[j]===before[j])++j;
   for(let n=j+1;n<=M;++n){
     a[n]=word[n-1]==="+"?1:word[n-1]==="-"?-1:0;
     let v=n*a[n];for(let i=1;i<n;++i)v-=a[i]*g[n-i];
     g[n]=((v%p)+p)%p;
   }
   byWord.set(word,sites.map(n=>g[n]));before=word;
 }
 for(const [id,w] of words)out.set(id,byWord.get(w.slice(0,M)));
 return out;
}
function signatures(d,k,sites,p){
 const weighted=sites.map(j=>j*k),C=ghostCache(d.cword,weighted,p),F=ghostCache(d.first,weighted,p),keys=new Map();
 function key(f,c){const x=C.get(c),y=F.get(f);return x.map((v,i)=>(v-y[i]+p)%p).join(",");}
 for(const [f,c] of d.cases){
   const id=key(f,c);if(!keys.has(id)){const res=Array(weighted[weighted.length-1]+1).fill(0);
     id.split(",").forEach((v,i)=>res[weighted[i]]=Number(v));keys.set(id,{res,id:c,code:f,count:0});}
   ++keys.get(id).count;
 }
 return {keys,key};
}
module.exports={decodePacket,ghostCache,signatures};
