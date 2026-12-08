'use strict';
const F=require('./three-new-seeds.js');
const isqrt=n=>{if(n<2n)return n;let a=1n<<BigInt(Math.ceil(n.toString(2).length/2)),b=(a+n/a)/2n;while(b<a){a=b;b=(a+n/a)/2n}return a};
function gather(g,q){return [...g.free,...q.extra.flatMap(k=>g.singles.get(k)||[]),...(g.pairs.get(q.extra.join('|'))?.rows||[])];}
function rationalGraph(rows,K,t){
 const d=BigInt(t[1]),scale=96n*d,known=new Set(K.map(v=>(scale*BigInt(v)).toString()));
 const v=rows.flatMap(r=>{const X=BigInt(r.X),L=BigInt(r.v[0]),h=scale*L-X*X;return [1,-1].map(sign=>({X,L,h,sign}))});
 const a=v.map(()=>[]);
 for(let i=0;i<v.length;i++)for(let j=0;j<i;j++){
  const A=v[i],B=v[j],m=scale*(A.L+B.L)-2n*A.X*B.X,p=A.h*B.h,z=isqrt(p),sg=A.sign*B.sign;
  const k=z*z===p?(m-2n*BigInt(sg)*z).toString():[m,p,sg].join('/');
  a[i][j]=a[j][i]=known.has(k)?null:k;
 }
 return a;
}
function fits(graph,goal,budget){
 function visit(selection,pool,colours){
  if(selection.length>=goal)return true;
  for(let i=0;i<pool.length&&selection.length+pool.length-i>=goal;i++){
   const v=pool[i],c=new Set(colours);
   for(const w of selection){const e=graph[v][w];if(e!==null)c.add(e);}
   if(c.size>budget)continue;
   const next=pool.slice(i+1).filter(w=>{
    const labels=new Set(c);for(const u of [...selection,v]){const e=graph[u][w];if(e!==null)labels.add(e);}
    return labels.size<=budget;
   });
   if(visit([...selection,v],next,c))return true;
  }
  return false;
 }
 return visit([],graph.map((_,i)=>i),new Set());
}
function physicalRows(s){return F.possible(s).filter(p=>!p.L.some(([a,b])=>b===0&&a<=0)&&!(p.X[1]===0&&p.L[0][1]===0&&96*p.L[0][0]<=p.X[0]**2));}
function normalize(p){
 const g=(a,b)=>b?g(b,a%b):Math.abs(a);while(p.length&&p.at(-1)===0)p.pop();if(!p.length)return [];
 const k=p.reduce((v,c)=>g(v,c),0)*Math.sign(p.at(-1));return p.map(c=>c/k);
}
function doubleSupports(s,rows){
 const g=F.profiles(s,rows,null),rat=new Map(),quad=new Map();let generic=0;
 for(const q of g.palettes){
  if(q.extra.length!==2)throw Error('non-full generic palette');
  const K=[...g.K,...q.extra].map(k=>k.split(',').map(Number)),rr=gather(g,q);
  let doubles=0;
  for(const {p}of rr){
   let always=false;
   for(const k of K){
    const [a,b]=p.X,[u,v]=p.L[0],P=normalize([96*u-a*a-24*k[0],96*v-2*a*b-24*k[1],-b*b]);
    const insert=(a,b)=>{const f=F.fraction(a,b);rat.set(f.join(','),f);};
    if(!P.length){always=true;continue;}
    if(P.length===2)insert(-P[0],P[1]);
    if(P.length===3){
     const [c,b,a]=P,D=b*b-4*a*c;if(D<0)continue;
     const y=Math.floor(Math.sqrt(D));if(y*y===D){insert(-b+y,2*a);insert(-b-y,2*a);}
     else quad.set(P.join(','),P);
    }
   }
   if(always)doubles++;
  }
  generic=Math.max(generic,rr.length+doubles);
 }
 return {generic,rat:[...rat.values()],quad:[...quad.values()]};
}
function gradeRational(i){
 const s=F.seedCharts()[i],rows=physicalRows(s),ds=doubleSupports(s,rows),roots=F.dedup([...F.supports(s,rows),...ds.rat]);
 let physical=0,graded=0;const danger=[];
 for(const t of roots){
  const g=F.profiles(s,rows,t);if(!g)continue;physical++;
  for(const q of g.palettes){
   const actual=gather(g,q),K=[...g.K,...q.extra];graded++;
   if(fits(rationalGraph(actual,K,t),9,2-q.extra.length))danger.push({t,extra:q.extra,n:actual.length});
  }
 }
 return {i,generic:ds.generic,quadratic:ds.quad.length,roots:roots.length,physical,graded,danger};
}
module.exports={gather,rationalGraph,fits,physicalRows,doubleSupports,gradeRational};