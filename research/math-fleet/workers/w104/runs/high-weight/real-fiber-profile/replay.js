"use strict";
// Exact real-fiber replay, integer binary fields, no dependencies.
function census(m) {
 const q=2**m,mask=q-1,poly={2:7,3:11,4:19,5:37,6:67,7:131,8:283,9:529,10:1033}[m];
 const mul=(a,b)=>{let r=0;while(b){if(b&1)r^=a;b>>=1;a<<=1;if(a&q)a^=poly}return r};
 const pow=(x,n,prod=mul)=>{let r=1;while(n){if(n%2)r=prod(r,x);x=prod(x,x);n=Math.floor(n/2)}return r};
 const inv=x=>x?pow(x,q-2):0;
 const trace=x=>{let t=0;for(let i=0;i<m;i++){t^=x;x=mul(x,x)}return t};
 for(let a=1;a<q;a++)if(mul(a,inv(a))!==1)throw Error("bad base modulus "+m);
 let eta=1;while(trace(eta)!==1)eta++;
 const prod=(x,y)=>{const a=x&mask,b=x>>m,c=y&mask,d=y>>m,bd=mul(b,d);return (mul(a,c)^mul(eta,bd))|((mul(a,d)^mul(b,c)^bd)<<m)};
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 const base=new Int32Array(q),root=new Int32Array(q).fill(-1);
 for(let x=0;x<q;x++){base[inv(x)^inv(x^1)]++;root[mul(x,x)^x]=x}
 const B=base.reduce((n,b)=>n+(b>0),0);
 const pairs=[];for(let a=0;a<q;a+=2){const v=q|a,vi=pow(v,q*q-2,prod);pairs.push({v,N:mul(a,a)^a^eta,F:vi,u:prod(v^1,vi)})}
 const out={m,poly,eta,B,units:0,old:0,strong:0,exact:0,direct:0,strong_extra:[],exact_extra:[],survivors:[]};
 for(let a=0;a<=q;a++){
  const r=(2*a+1)%(q+1);
  if(gcd(r,q+1)===1){
   out.units++;
   const groups=Array.from({length:q},()=>[]);
   for(const p of pairs){
    const g=p.F>>m;
    if(!g)throw Error("zero derivative");
    const A=p.F^prod(g,p.v);
    if(A>=q)throw Error("non-real A");
    groups[g].push({N:p.N,A});
   }
   const hist=Int32Array.from(base);let C=0;
   for(let g=1;g<q;g++){
    const G=groups[g];hist[g]+=2*G.length;C+=G.length*(G.length-1)/2;
    for(let i=0;i<G.length;i++)for(let j=0;j<i;j++){
     const p=G[i].N^G[j].N,w=root[p],c=G[i].A^G[j].A;
     if(w<=1)throw Error("bad AS root");
     for(const z of [w,w^1]){
      const b=mul(z,c^mul(z,g));
      if(!b)throw Error("zero cross output");
      hist[b]+=4;
     }
    }
   }
   const old=4*C>=q,strong=3*C>q-1-B,exact=hist.some(x=>x>4);
   if((old||strong)&&!exact)throw Error("false exclusion");
   if(hist.reduce((x,y)=>x+y,0)!==2*q+8*C)throw Error("mass mismatch");
   if(old)out.old++;if(strong)out.strong++;if(exact)out.exact++;
   if(strong&&!old)out.strong_extra.push(r);if(exact&&!old)out.exact_extra.push(r);if(!exact)out.survivors.push(r);
   if(m<=6||(m<=8&&[1,3,5,9].includes(r))){
    const direct=new Int32Array(q),d=((a*(q-1)-1)%(q*q-1)+q*q-1)%(q*q-1);
    for(let x=0;x<q*q;x++){const b=pow(x,d,prod)^pow(x^1,d,prod);if(b<q)direct[b]++}
    if(direct.some((v,i)=>v!==hist[i]))throw Error("direct mismatch "+m+" "+r);
    out.direct++;
   }
  }
  for(const p of pairs)p.F=prod(p.F,p.u)
 }
 return out;
}
console.log(JSON.stringify([2,3,4,5,6,7,8,9,10].map(census),null,2));
