'use strict';
const {int,plus,minus,times,neg,frac,radical,over}=require('../six-higher-model-nine-real-census.js');
const {zmul,zbar,dist,divide,square}=require('../six-higher-model-one-real-intervals.js');
const {records}=require('./residue-scan.js');
const V=(p,q)=>p.map((v,i)=>minus(v,q[i])),dot=(a,b)=>plus(times(a[0],b[0]),times(a[1],b[1])),det=(a,b)=>minus(times(a[0],b[1]),times(a[1],b[0]));
const ratio=(a,b)=>b[0]>0n?divide(a,b):b[1]<0n?neg(divide(a,neg(b))):null;
function phase(box){const x=frac(box.map(BigInt),2n);return [x,radical(minus(int(1),square(x)))];}
function positive(u,k){let z=[int(1),int(0)];for(let i=0;i<Math.abs(k);i++)z=zmul(z,k<0?zbar(u):u);return z;}
function distinctHost(B,u,v,s){
 const occurs=(a,b)=>{const U=u[Math.abs(a)],V=v[Math.abs(b)];return U[0]===V[0]&&U[1]===V[1]&&U[2]*Math.sign(a)===-V[2]*Math.sign(b)*s;};
 for(const [a,b] of B.H)if(occurs(a,b))return false;
 for(let j=0;j<B.H.length;j++)for(const [c,d] of B.H.slice(0,j)){const [a,b]=B.H[j];if(occurs(a-c,b-d)||occurs(a+c,b+d))return false;}return true;
}
function moreThanEight(all){let end=null,n=0;for(const z of all.slice().sort((a,b)=>a[1]<b[1]?-1:a[1]>b[1]?1:0))if(end===null||z[0]>end){end=z[1];if(++n===9)return true;}return false;}
function gradeOne(m,B,U,V0,ids){
 const k=[10,6][m],pins=B.pins.map(([a,b])=>zmul(positive(U,a),positive(V0,b))),old=B.H.map(([a,b])=>dist([int(1),int(0)],zmul(positive(U,a),positive(V0,b))));
 const sites=[],singular=[],edges=B.axes.map(e=>{for(let i=0;i<5;i++)for(let j=0;j<i;j++)if(B.pins[i].every((v,h)=>B.pins[j][h]+v===e[h]))return [i,j];throw Error('missing bisector endpoints');});
 for(const id of ids){const w=B.words[id];let p,sp;
  if(!w[0]){const [,i,j,l,a,b,c]=w,T=V(pins[j],pins[i]),W=V(pins[l],pins[i]),E=frac(minus(old[a],old[b]),2n),F=frac(minus(old[a],old[c]),2n),h=det(T,W);
   p=[ratio(minus(times(E,W[1]),times(T[1],F)),h),ratio(minus(times(T[0],F),times(E,W[0])),h)];sp=[[i,a],[j,b],[l,c]];
  }else{const [,g,i,j,a,b]=w,[a0,a1]=edges[g],d=V(pins[a1],pins[a0]),axis=[neg(d[1]),d[0]],pi=B.groups[g][i],pj=B.groups[g][j],h=dot(axis,V(pins[pj],pins[pi])),t=ratio(frac(minus(old[a],old[b]),2n),h);
   p=t?axis.map(x=>times(x,t)):[null,null];sp=[[pi,a],[pj,b]];}
  if(!p[0]||!p[1]){singular.push(id);continue;}
  const rays=pins.map(x=>dist(p,x));if(sp.some(([i,j])=>!over(rays[i],old[j]))||moreThanEight([...old,...rays]))continue;
  sites.push({p,rays,id});
 }
 if(sites.length+singular.length<k)return {upper:5+([2,6][m])+sites.length+singular.length};
 const EE=sites.map((a,i)=>sites.slice(0,i).map(b=>dist(a.p,b.p)));let max=0;
 function visit(chosen,start,palette){max=Math.max(max,chosen.length);if(max+singular.length>=k)return;
  for(let j=start;j<sites.length;j++){if(chosen.length+sites.length-j<=max||max+singular.length>=k)return;const q=palette.concat(sites[j].rays,chosen.map(i=>EE[j][i]));if(!moreThanEight(q))visit([...chosen,j],j+1,q);}}
 visit([],0,old);const upper=5+[2,6][m]+max+singular.length;
 return {upper,...(upper>=17?{singular,possible:sites.map(s=>s.id)}:{})};
}
function grade(D){const m=D.model,B=records(m),z={first:D.h,model:m,pairs:0,badHost:0,closed:0,maximum:0,tails:[]};
 for(let i=0;i<D.firstRoots.length;i++)for(let j=0;j<D.seconds.length;j++){const q=D.seconds[j];if(q.powers&&(q.roots.length!==q.powers.length||D.firstRoots.length!==D.firstPowers.length))throw Error('phase metadata count');
  const U=phase(D.firstRoots[i]);for(let l=0;l<q.roots.length;l++)for(const s of [-1,1]){z.pairs++;if(q.powers&&!distinctHost(B,D.firstPowers[i],q.powers[l],s)){z.badHost++;continue;}
   const v=phase(q.roots[l]),r=gradeOne(m,B,U,s<0?zbar(v):v,q.ids);if(r.upper<17){z.closed++;z.maximum=Math.max(z.maximum,r.upper);}else z.tails.push({i,j,l,s,...r});}}
 return z;}
module.exports={grade,gradeOne,distinctHost,phase,moreThanEight};
if(require.main===module){const fs=require('fs'),[f,out]=process.argv.slice(2);fs.writeFileSync(out,JSON.stringify(grade(JSON.parse(fs.readFileSync(f))))+'\n');}
