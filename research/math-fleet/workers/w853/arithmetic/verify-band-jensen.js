"use strict";
// Independent verifier. It uses a different calculation of every reference cofactor,
// signed BigInt log bounds and a disjoint-prefix check; search heuristics are unused.
function replayCert(pkt) {
 const n=pkt.n, full=(1<<n)-1, cap=full+1, rank=new Uint8Array(cap), ix=new Uint8Array(cap);
 if(!Number.isInteger(n)||n<4||n>21)throw Error("invalid n");
 for(let d=0;d<n;d++)ix[1<<d]=d;for(let m=1;m<cap;m++)rank[m]=1+rank[m&(m-1)];
 const fac=[1n];for(let j=1;j<=n;j++)fac[j]=fac[j-1]*BigInt(j);
 const logs=new Map(),scale=1n<<72n;
 function smallLog(a,b){
   const x=a-b,y=a+b;let num=x,den=y,s=0n;
   for(let j=1;j<57;j+=2){s+=2n*scale*num/(den*BigInt(j));num*=x*x;den*=y*y;}
   // The remainder is at most 2*(1/3)^57/(57*(1-1/9)) < 2^-72.
   return [s,s+29n];
 }
 const ln2=smallLog(2n,1n);
 function lnInt(x){if(logs.has(x))return logs.get(x);
   const e=BigInt(x.toString(2).length-1),v=smallLog(x,1n<<e);
   const out=[e*ln2[0]+v[0],e*ln2[1]+v[1]];logs.set(x,out);return out;}
 function weightData(g){
   if(g.length!==n||g[0]!==0||g.slice(1).some(x=>!Number.isSafeInteger(x)||x<=0))throw Error("reference");
   const mat=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>BigInt(g[Math.abs(i-j)])));
   const b=Array(n).fill(0n),v=Array(cap),rows=[];v[0]=1n;let p=0n;
   for(let skip=0;skip<n;skip++){
     rows.length=0;for(let i=0;i<n;i++)if(i!==skip)rows.push(mat[i]);
     for(let m=1;m<full;m++){
       const c=rows[rank[m]-1];let y=0n;
       for(let rem=m;rem;rem&=rem-1){const bit=rem&-rem;y+=c[ix[bit]]*v[m^bit];}v[m]=y;
     }
     let subtotal=0n;
     for(let j=0;j<n;j++){const d=Math.abs(skip-j),x=mat[skip][j]*v[full^(1<<j)];b[d]+=x;subtotal+=x;}
     if(skip&&subtotal!==p)throw Error("inconsistent cofactor expansion");p=subtotal;
   }
   return {p,b,order:Array.from({length:n-1},(_,i)=>i+1).sort((i,j)=>b[i]>b[j]?-1:b[j]>b[i]?1:i-j)};
 }
 function terminalPermanent(f){
   const A=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>BigInt(f[Math.abs(i-j)])));
   const d=Array(cap).fill(0n);d[0]=1n;
   for(let m=0;m<full;m++){const x=d[m];if(!x)continue;const row=A[rank[m]];
     for(let v=full^m;v;v&=v-1){const b=v&-v;d[m|b]+=x*row[ix[b]];}}
   return d[full];
 }
 const id=Array.from({length:n},(_,k)=>k),cache=new Map();
 function get(g){const k=g.join(',');if(!cache.has(k))cache.set(k,weightData(g));return cache.get(k);}
 const base=get(id).p;if(String(base)!==pkt.identity)throw Error("wrong natural permanent");
 const trie={};let covered=0n,jensen=0,exact=0;const atOrBelow=[];
 for(const l of pkt.leaves){
   const f=Array(n).fill(0);let w=1,node=trie;
   for(const d of l.placed){
     if(!Number.isInteger(d)||d<=0||d>=n||f[d]||node.terminal)throw Error("invalid/overlapping prefix");
     f[d]=w++;node=node[d]??=(Object.create(null));
   }
   if(Object.keys(node).length||w>n)throw Error("overlapping/excess prefix");node.terminal=true;
   if(l.r!==undefined){
     const g=pkt.references[l.r];if(!g)throw Error("unknown reference");const {p,b,order}=get(g);
     for(const d of order)if(!f[d])f[d]=w++;
     // Check the exact real supporting inequality by a one-sided fixed-point certificate.
     let lower=p*(lnInt(p)[0]-lnInt(base)[1]);
     for(let d=1;d<n;d++)lower+=b[d]*(lnInt(BigInt(f[d]))[0]-lnInt(BigInt(g[d]))[1]);
     if(lower<=0n)throw Error("uncertified Jensen cut "+l.placed.join(","));
     jensen++;
   }else{
     if(w!==n-1)throw Error("nonterminal exact evaluation");
     for(let d=1;d<n;d++)if(!f[d])f[d]=w;
     const p=terminalPermanent(f);if(String(p)!==l.exact)throw Error("wrong leaf permanent");
     if(p<=base)atOrBelow.push({bands:f,value:String(p)});exact++;
   }
   covered+=fac[n-1-l.placed.length];
 }
 if(covered!==fac[n-1])throw Error("incomplete factorial coverage");
 if(atOrBelow.length!==1||atOrBelow[0].bands.some((d,i)=>d!==i))throw Error("unique minimizer check failed");
 return {n,covered:String(covered),jensen,exact,referenceCount:pkt.references.length,computedMarginalProfiles:cache.size,
   identity:String(base),atOrBelow,verified:true};
}
module.exports={replayCert};if(require.main===module){const pkt=JSON.parse(require("fs").readFileSync(process.argv[2],"utf8"));console.log(JSON.stringify(replayCert(pkt),null,2));}
