import fs from 'node:fs';
function solve(rows){
 const assert=(x)=>{if(!x)throw Error("assert")};const gcd=(a,b)=>b?gcd(b,a%b):a;
 const cap=(q,r)=>{let w=q;for(let d=1;d<=r-2;d++)w=Math.min(w,q/gcd(q,d));return q*w};
 const factors=n=>{let f=[];for(let x=1;x*x<=n;x++)if(n%x===0){f.push([x,n/x]);if(x*x!==n)f.push([n/x,x])}return f};
 let out=[],factorTests=0,qTests=0,divTests=0,checkTests=0;
 for(let [m,c,h,a,b,r,q0] of rows){
   let L=m-h-r,ell=Math.ceil(L/a),old=0;
   for(let q=Math.max(2,r-1,Math.ceil(Math.sqrt(b)));q<ell;q++)if(cap(q,r)>=b){old=q;break}
   assert(old>0);let best=[m,c,h,a,b,r,old];let fs=new Map;
   for(let rr=2;rr<=old;rr++)for(let hh=1;hh<=4;hh++){
     let LL=m-hh-rr,nn=c-hh-rr;
     if(!fs.has(LL))fs.set(LL,factors(LL));
     for(let [aa,bb] of factors(nn)){
       factorTests++;
       if(aa<2||bb<2||Math.max(aa,bb)>=LL||aa*bb<LL)continue;
       let ee=Math.ceil(LL/aa),lo=Math.max(2,rr-1,Math.ceil(Math.sqrt(bb))),hi=Math.min(ee-1,best[6]-1);
       if(lo>hi)continue;
       let bad=false;for(let [x,y] of fs.get(LL)){divTests++;if(x<=aa&&y<=bb){bad=true;break}}
       if(bad)continue;
       for(let q=lo;q<=hi;q++){qTests++;if(cap(q,rr)>=bb){best=[m,c,hh,aa,bb,rr,q];break}}
     }
   }
   const [mm,cc,hh,aa,bb,rr,q]=best,LL=mm-hh-rr;
   assert(mm===m&&cc===c&&aa*bb+hh+rr===c&&Math.max(aa,bb)<LL&&aa*bb>=LL&&q<Math.ceil(LL/aa)&&rr<=q+1);
   for(let x=1;x<=aa;x++){checkTests++;assert(LL%x!==0||LL/x>bb)}
   let w=q;for(let d=1;d<=rr-2;d++)if(q%d===0)w=Math.min(w,q/d);
   assert(w*q>=bb);
   out.push([...best,old,w]);
 }
 return {out,summary:{rows:out.length,improved:out.filter(x=>x[6]<x[7]).length,oldSum:out.reduce((s,x)=>s+x[7],0),newSum:out.reduce((s,x)=>s+x[6],0),maxNew:Math.max(...out.map(x=>x[6])),rectangles:out.filter(x=>x[8]<x[6]).length,factorTests,qTests,divTests,checkTests}};
}
const rows=JSON.parse(fs.readFileSync(new URL('../middle-modular-grid/original-projection.json',import.meta.url),'utf8'));
console.log(JSON.stringify(solve(rows),null,2));
