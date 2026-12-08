'use strict';
const fs=require('fs'),{distinctSites}=require('./distinct-mixed-phase-pairs.js'),{core}=require('./five-circular-eight-three-real-populations.js'),{int,frac,minus,radical}=require('./six-higher-model-nine-real-census.js'),{zbar,square}=require('./six-higher-model-one-real-intervals.js');
const intersects=(a,b)=>a[0]<=b[1]&&b[0]<=a[1],on=(t,v)=>v[0]<=t&&t<=v[1];
function frames(T){return T.rootBoxes.map(b=>{const h=b.map(BigInt),x=frac(h,2n);return {t:h,v:[x,radical(minus(int(1),square(x)))]};});}
function pairMasks(rects,wild){const upper=(active)=>{let m=0;for(const a of active){const y=a.R[1][0];m=Math.max(m,new Set(active.filter(z=>on(y,z.R[1])).map(z=>z.id)).size);}return m;};
 let max=0;for(const a of rects){const x=a.R[0][0],active=rects.filter(z=>on(x,z.R[0]));max=Math.max(max,upper(active));if(max+wild.length>=8)return 8;}return max+wild.length;}
function grade(data,roots,start,end){const points=new Map(),get=i=>{if(!points.has(i))points.set(i,frames(roots[i]));return points.get(i);},out=[];
 for(let k=start;k<Math.min(end,data.strong.length);k++){const group=data.strong[k],[pi,qi]=group.pair,pp=data.polys[pi],qq=data.polys[qi],p=get(pi),q=get(qi),r={k,phasePairs:2*p.length*q.length,torsion:0,collisions:0,wordCut:0,paletteCut:0,residual:[],maxQualifiedWordsCappedAtEight:0,maxExtras:0};
 if(roots[pi].torsionOrder&&roots[qi].torsionOrder){r.torsion=r.phasePairs;out.push(r);continue;}
 const same=pi===qi,opposite=pp.length===qq.length&&pp.every((v,i)=>BigInt(v)===(i%2===(pp.length-1)%2?1n:-1n)*BigInt(qq[i]));
 for(const [i,P] of p.entries())for(const [j,Q] of q.entries()){if((same&&P.t[0]===Q.t[0]&&P.t[1]===Q.t[1])||(opposite&&P.t[0]===-Q.t[1]&&P.t[1]===-Q.t[0])){r.collisions+=2;continue;}
 for(let s=0;s<2;s++){const qv=s?zbar(Q.v):Q.v,A=[P.v,zbar(P.v),qv,zbar(qv)],rects=[],wild=[];
  for(const id of group.ids){const Rs=distinctSites(A,'full',data.words[id]);if(Rs===null)wild.push(id);else for(const R of Rs)rects.push({id,R});}
  let bound=wild.length+new Set(rects.map(v=>v.id)).size;if(bound>=8)bound=pairMasks(rects,wild);r.maxQualifiedWordsCappedAtEight=Math.max(r.maxQualifiedWordsCappedAtEight,Math.min(8,bound));
  if(bound<8){r.wordCut++;continue;}if(wild.length>=8){r.residual.push([i,j,s,'eight unconstrained words']);continue;}
  const C=core(P.v,qv);let max=0,failed=false;
  for(const a of rects){const ids=new Set(wild);for(const b of rects)if(intersects(a.R[0],b.R[0])&&intersects(a.R[1],b.R[1]))ids.add(b.id);
   if(ids.size<8)continue;const words=new Map();for(const id of ids){const v=data.words[id],w=v[0]<v[1]?v:[v[1],v[0],v[3],v[2]];words.set(w.join(),w);}
   const n=C.population(a.R,[...words.values()],64);if(n===null||n>=12){failed=true;break;}max=Math.max(max,n);}
  if(failed)r.residual.push([i,j,s,'population']);else{r.maxExtras=Math.max(r.maxExtras,max);r.paletteCut++;}
 }}out.push(r);}
 return out;}
module.exports={grade};
if(require.main===module){const [D,F,s,e,out]=process.argv.slice(2);fs.writeFileSync(out,JSON.stringify(grade(JSON.parse(fs.readFileSync(D)),JSON.parse(fs.readFileSync(F)),Number(s),Number(e))));}
