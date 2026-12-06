"use strict";
// Search over every flat-support output and every first raw factor within
// a specified Hamming radius on its given prefix. Remaining signs are free.
// The input table independently exhausts every possible raw seventh row.
function prefixSets(table,p){
 const sets=Array.from({length:6},()=>new Set());
 for(const row of table.rows){
   const v=row.prefix.map(x=>(7*x%p+p)%p);let key="";
   for(let i=0;i<v.length;++i){key+=(i?",":"")+v[i];sets[i].add(key);}
   for(const [lo,hi] of row.runs)for(let x=lo;x<=hi;x+=38)sets[5].add(key+","+((7*x%p+p)%p));
 }
 return sets;
}
function hamming(first,request,table){
 const {held,N,radius,cap=50000000,p=1000003,initial="",stop=Infinity,forbiddenOutput=null}=request;
 if(first.length<held||N<held||initial.length>N||N>150||radius<0)throw Error("invalid dimensions");
 const sets=table.precomputed||prefixSets(table,p);
 const seventh=new Map([7,49,77,91,119,133].map((v,i)=>[v,i]));
 const a=new Int8Array(N+1),c=new Int8Array(N+1),uf=new Int32Array(N+1),uc=new Int32Array(N+1),par=new Uint8Array(N+1);
 a[0]=c[0]=1;par[0]=1;
 for(let k=1;k<=9;++k)for(let n=k;n<=N;++n)par[n]^=par[n-k];
 const counts=Array(N+1).fill(0),hits=[],mod=x=>(x%p+p)%p;
 const extra=table.additional||new Map(),rawKeys={2:"",3:"",5:""};
 let visited=0,complete=true;
 function dfs(n,flips,key,stillMatches){
   if(++visited>cap){complete=false;return;}
   let f0=0,c0=0;
   for(let j=1;j<n;++j){f0-=a[j]*uf[n-j];c0-=c[j]*uc[n-j];}
   const incumbent=first[n-1]==="-"?-1:1;
   const opts=n<=initial.length?[initial[n-1]==="+"?1:-1]:n<=held?(flips===radius?[incumbent]:[incumbent,-incumbent]):[1,-1];
   for(const s of opts){const nf=flips+(n<=held&&s!==incumbent?1:0);if(nf>radius)continue;
     a[n]=s;uf[n]=mod(f0+n*s);
     for(const v of par[n]?[1,-1]:[0]){
       c[n]=v;uc[n]=mod(c0+n*v);const residual=mod(uc[n]-uf[n]);
       if(n%2&&n%3&&n%5&&n%7&&residual!==0)continue;
       let nk=key;
       if(seventh.has(n)){
         const i=seventh.get(n);nk=key+(i?",":"")+residual;
         if(!sets[i].has(nk))continue;
       }
       const match=stillMatches&&forbiddenOutput!==null&&forbiddenOutput[n-1]===(v===1?"+":v===-1?"-":"0");
       if(match&&n===forbiddenOutput.length)continue;
       const event=extra.get(n);let before=null;
       if(event){
         before=rawKeys[event.k];
         const combined=before+(event.i?",":"")+residual;
         if(!event.set.has(combined))continue;
         rawKeys[event.k]=combined;
       }
       ++counts[n];
       if(n===N){
         hits.push({first:Array.from(a.slice(1),x=>x===1?"+":"-").join(""),
                    output:Array.from(c.slice(1),x=>x===1?"+":x===-1?"-":"0").join(""),flips:nf});
         if(hits.length>=stop){complete=false;return;}
       }else dfs(n+1,nf,nk,match);
       if(event)rawKeys[event.k]=before;
       if(!complete)return;
     }
   }
 }
 dfs(1,0,"",true);return {request,visited,complete,counts,hits};
}
module.exports={prefixSets,hamming};
