'use strict';
const F=require('./pair-forms.js'),L=require('./pair-lines.js'),H=require('./bisector-system.js'),G=require('./antipodal-grade.js'),P=require('../five-chord/projection.js'),A=require('../five-chord/one-old-axial.js'),I=require('../triangle-calibration/integer-interval.js'),St=require('../five-chord/sturm.js');
const unit=1n<<72n,ceil=(a,b)=>a>=0n?(a+b-1n)/b:-((-a)/b);
function rational(p,root){
 const d=p.at(-1)<0n?-p.at(-1):p.at(-1),n=ceil(BigInt(root.l)*d,unit);
 if(n*unit>BigInt(root.h)*d||St.sign(p,n,d)!==0)return null;
 return [Number(n),Number(d)];
}
function form(v,l){
 const r=[v[0]*l.d,0];for(let j=0;j<3;j++){r[0]+=v[j+1]*l.u[j];r[1]+=v[j+1]*l.w[j]}return r;
}
function gram(l){return H.gram(l.u.map((u,j)=>P.add([BigInt(u),BigInt(l.w[j])],[])),P.C(l.d))}
function evaluate(l,f,q){
 const rat=rational(f,q),key=p=>{
   if(!rat)return p.join(',');
   const a=p[0]*rat[1]+p[1]*rat[0];if(!Number.isSafeInteger(a))throw Error('integer overflow');return String(a);
 };
 const iv=I.fromRoot(q.l,q.h,unit),xs=l.u.map((u,j)=>I.over(I.plus(I.point(u),I.times(I.point(l.w[j]),iv)),I.point(l.d)));
 const [a,b,c]=xs,sc=c[0]<0n?I.times(c,I.point(-1)):c;
 if(a[1]<=0n||b[1]<=a[0]||sc[1]<=b[0]||sc[0]>=2n*I.S)return null;
 const old=F.old.map(x=>form(F.sc(x,2),l)),kk=new Set(old.map(key));if(kk.size!==7||kk.has(key([0,0])))return null;
 const sum=(x,y)=>[x[0]+y[0],x[1]+y[1]],pairs=new Map(),unitForm=form([2,0,0,0],l),skip=new Set([key(F.sc(unitForm,2)),key(F.sc(unitForm,4))]);
 for(let i=0;i<7;i++)for(let j=0;j<=i;j++){const v=sum(old[i],old[j]),k=key(v);if(!skip.has(k))pairs.set(k,{v,n:(pairs.get(k)?.n||0)+1})}
 const p=[...pairs.values()].filter(v=>v.n>=2),base=p.reduce((s,{n})=>s+n*(n-1)*(n-2)/6,0);
 const colors=old.map(y=>I.over(I.plus(I.point(y[0]),I.times(I.point(y[1]),iv)),I.point(2*l.d)));
 if(base>=5){const maximum=G.seven(...xs,colors);return {base,palettes:1,maximum,allSeven:true}}
 const extra=F.forms().extra,seen=new Set(),chosen=[];
 for(const e of extra){const v=form(e,l),k=key(v);if(kk.has(k)||seen.has(k))continue;seen.add(k);
   let n=base;
   for(const m of p)if(key(sum(v,v))===key(m.v)||old.some(x=>key(sum(x,v))===key(m.v)))n+=m.n*(m.n-1)/2;
   if(n>=5)chosen.push(v);
 }
 if(!chosen.length)return {base,palettes:0,maximum:0};
 let maximum=0;for(const p of chosen){const z=I.over(I.plus(I.point(p[0]),I.times(I.point(p[1]),iv)),I.point(2*l.d));
   if(z[1]<=0n)continue;const K=[...colors,z];maximum=Math.max(maximum,G.cutoff(a,G.candidates(...xs,K),K));}
 return {base,palettes:chosen.length,maximum};
}
function execute(){
 const lines=L.lines(),out=[],hist={};let roots=0,physical=0,ruled=0;
 for(const [i,l] of lines.entries()){
   const f=A.squarefree(gram(l));
   if(!f.length)throw Error('a ruled Gram line enters the strict chamber');
   if(f.length===1)continue;
   for(const q of G.realRoots(f)){roots++;const r=evaluate(l,f,q);if(!r)continue;physical++;
    if(r.palettes){out.push({i,f:P.key(f),q:q.l,...r});hist[r.maximum]=(hist[r.maximum]||0)+1;}
   }
 }
 return {lines:lines.length,roots,physical,passing:out.length,hist,out};
}
module.exports={form,gram,rational,evaluate,execute};
