'use strict';
const P=require('../five-chord/projection.js'),A=require('../five-chord/one-old-axial.js'),E=require('../five-chord/one-old-special.js'),H=require('./bisector-system.js');
const {key,sub,add,mul,sq,gcd,scale}=P;
function field(f){
 const L=f.at(-1),v=f.length===3?f[1]:0n,w=f.length===3?L*f[0]:0n;
 const plus=(a,b)=>[a[0]+b[0],a[1]+b[1]],minus=(a,b)=>[a[0]-b[0],a[1]-b[1]];
 const times=(a,b)=>[a[0]*b[0]-w*a[1]*b[1],a[0]*b[1]+a[1]*b[0]-v*a[1]*b[1]];
 const c=n=>[BigInt(n),0n],U=f.length===3?[0n,1n]:[-f[0],0n],zero=a=>a[0]===0n&&a[1]===0n;
 const eval2=p=>{if(p.length>3)throw Error('matrix degree');let a=c(0);for(let i=0;i<p.length;i++){
   let q=c(p[i]*L**BigInt(2-i));for(let j=0;j<i;j++)q=times(q,U);a=plus(a,q);
  }return a;};
 const trim=p=>{while(p.length&&zero(p.at(-1)))p.pop();return p};
 const padd=(p,q)=>trim(Array.from({length:Math.max(p.length,q.length)},(_,i)=>plus(p[i]??c(0),q[i]??c(0))));
 const pmul=(p,q)=>{if(!p.length||!q.length)return [];const z=Array(p.length+q.length-1).fill(c(0));for(let i=0;i<p.length;i++)for(let j=0;j<q.length;j++)z[i+j]=plus(z[i+j],times(p[i],q[j]));return trim(z)};
 function norm(q){const g=q.map(a=>a[0]),h=q.map(a=>a[1]);return f.length===2?add(g,[]):add(sub(sq(g),scale(mul(g,h),v)),scale(sq(h),w))}
 return {plus,minus,times,c,zero,eval2,padd,pmul,norm,L};
}
function line(row,f){
 const F=field(f),{eval2,minus,times,zero,c,padd,pmul}=F;
 const M=row.coeff.map(r=>r.map(eval2)),rhs=row.rhs.map(eval2),det=(a,b,c,d)=>minus(times(a,d),times(b,c));
 for(let i=0;i<3;i++)for(let j=0;j<i;j++)for(let a=0;a<3;a++)for(let b=0;b<a;b++){
   const d=det(M[i][a],M[i][b],M[j][a],M[j][b]);if(zero(d))continue;
   const k=3-a-b,abc=[[],[],[]];
   abc[a]=[det(rhs[i],M[i][b],rhs[j],M[j][b]),det(M[i][b],M[i][k],M[j][b],M[j][k])];
   abc[b]=[det(M[i][a],rhs[i],M[j][a],rhs[j]),det(M[i][k],M[i][a],M[j][k],M[j][a])];
   abc[k]=[c(0),d];
   const cube=times(times(d,d),d),p=pmul(abc[0],pmul(abc[1],abc[2])),sum=abc.reduce((s,x)=>padd(s,pmul(x,x)),[]);
   const gp=padd(padd([times(c(4),cube)],p),sum.map(q=>minus(c(0),times(d,q))));
   return {d,abc,f,poly:A.squarefree(F.norm(gp)),gp,missing:row.missing,labels:row.labels};
 }
 throw Error('non-rank-two exceptional line');
}
function all(){
 const z=H.splitCases().singular,fs=E.atoms(z.map(r=>({p:key(r.F)}))),out=[];
 for(const f of fs)for(const r of z)if(gcd(r.F,f).length===f.length)out.push(line(r.row,f));return out;
}
module.exports={field,line,all};
