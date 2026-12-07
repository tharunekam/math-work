"use strict";
const mod=(x,p)=>(x%p+p)%p;
function primes(N){const out=[];for(let p=2;p<=N;p++)if(out.every(d=>d*d>p||p%d!==0))out.push(p);return out;}
function classes(p){
 const squares=new Set(Array.from({length:p},(_,x)=>x*x%p));
 let ns=1;while(squares.has(ns))ns++;
 const needs=[1,ns],sets=needs.map(()=>new Set());
 for(let a=0;a<p;a++)for(let b=a;b<p;b++){
   const c=mod(-a-b,p);if(c<b)continue;
   const u=mod(a*b+a*c+b*c,p),idx=needs.indexOf(u);
   if(idx>=0)sets[idx].add(a*b*c%p);
 }
 return sets.map((set,i)=>{
   const t=[...set],good=new Uint8Array(p);
   for(let j=0;j<t.length;j++)for(let k=0;k<j;k++)good[(t[j]+t[k])%p]=1;
   const bad=good.reduce((s,v)=>s+1-v,0);
   return {u:needs[i],values:t.length,missing:bad};
 });
}
function table(p){
 const cells=Array.from({length:p},()=>new Set());
 for(let a=0;a<p;a++)for(let b=a;b<p;b++){
   const c=mod(-a-b,p);if(c<b)continue;
   cells[mod(a*b+a*c+b*c,p)].add(a*b*c%p);
 }
 return cells.map(cell=>{const t=[...cell],sums=new Uint8Array(p);
    for(let i=0;i<t.length;i++)for(let k=0;k<i;k++)sums[(t[i]+t[k])%p]=1;
    return {size:t.length,sums};});
}
function small(p,d){
 const tab=table(p),inv=new Int16Array(p);
 for(let a=1;a<p;a++)for(let b=1;b<p;b++)if(a*b%p===1)inv[a]=b;
 // If a quadratic Av²+Bv is constant, two splitting values already collide.
 const order=Array.from({length:p},(_,i)=>i).sort((a,b)=>tab[b].size-tab[a].size);
 function allowed(c3,c5,c6,c7,c8){
   for(const u of order){
     const A=mod(3*c6-8*u*c8,p),B=mod(3*c3-5*u*c5+7*u*u*c7,p);
     if(A===0){if(B===0&&tab[u].size>=2)return false;}
     else if(tab[u].sums[mod(-B*inv[A],p)])return false;
   }
   return true;
 }
 const comb=Array.from({length:9},(_,i)=>Array.from({length:9},(_,j)=>{
    if(j>i)return 0;let k=1;for(let v=1;v<=j;v++)k=k*(i+1-v)/v;return Math.round(k);
 }));
 const co=new Int16Array(9);
 co[d]=1;co[d-1]=d===7?1:0;
 let early=0,late=0,survive=0,totalBranches=0;
 for(let a6=0;a6<(d===8?p:1);a6++){
   if(d===8)co[6]=a6;
   for(let a5=0;a5<p;a5++){co[5]=a5;
     for(let a3=0;a3<p;a3++){co[3]=a3;totalBranches++;
       if(!allowed(a3,a5,co[6],co[7],co[8]))continue;
       early++;
       for(let a4=0;a4<p;a4++){
         co[4]=a4;late++;let pass=true;
         for(let t=1;t<p&&pass;t++){
           const pow=[1];for(let i=1;i<=d;i++)pow[i]=pow[i-1]*t%p;
           const c=new Int16Array(9);
           for(const j of [3,5,6,7,8]){
             let v=0;for(let i=j;i<=d;i++)v+=comb[i][j]*co[i]*pow[i-j];
             c[j]=v%p;
           }
           pass=allowed(c[3],c[5],c[6],c[7],c[8]);
         }
         if(pass)survive++;
       }
     }
   }
 }
 return {p,d,totalBranches,early,late,survive};
}
function run(){
 const eps=primes(899).filter(p=>p>=11).map(p=>({p,classes:classes(p)}));
 if(eps.some(z=>z.p>=97&&z.classes.every(c=>2+5*c.missing>=z.p)))throw Error("missing large finite certificate");
 const smallCases=[];
 for(const p of primes(89).filter(p=>p>=11))for(const d of [7,8])smallCases.push(small(p,d));
 if(smallCases.some(z=>z.survive!==0))throw Error("surviving polynomial");
 return {eps,smallCases};
}
console.log(JSON.stringify(run(),null,2));
