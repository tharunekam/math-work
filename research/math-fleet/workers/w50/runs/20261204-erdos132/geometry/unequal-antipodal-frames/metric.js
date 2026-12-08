'use strict';
const A=require('./words.js'),F=require('../centered-square/full-seed.js'),B=require('../four-six-ruler/observer-bank.js'),{add,sub,sc,mul,sq}=F;
function form(L,D,T,C){const H=sub(sc(T,D),sq(C));return {L,D,T,C,H,metric:(X,Y,sign=1)=>sub(add(sc(mul(T,sq(X)),D),sc(sq(Y),D*D)),sc(mul(C,mul(X,Y)),2n*D*BigInt(sign)))};}
function norms(Z,w){const {L,D,H,metric}=Z,[[a,b],[c,d]]=w.p,X=sub(L[a],L[b]),Y=sub(L[c],L[d]),target=sc(mul(L[w.r],H),16n*D);
 return [...new Map([1,-1].map(s=>{const x=sub(metric(X,Y,s),target);return [x.join(),x];})).values()];}
function possible(Z,eq,pos){const {L,D,T,C,H}=Z;return pos(T)&&pos(sub([D],T))&&!eq(sub([D],T))&&(eq(C)||pos(C))&&pos(H)&&!eq(H)&&L.every(p=>pos(p)&&!eq(p))&&!L.some((p,i)=>L.slice(0,i).some(q=>eq(sub(p,q))));}
function grade(Z,eq,pos){if(!possible(Z,eq,pos))return {valid:false,n:0,hit:false};
 const {L,D,T,C,H,metric}=Z,sites=[],radii=L.map(()=>0),has=p=>L.some(q=>eq(sub(q,p)));
 for(let i=0;i<8;i++){const r=L[i],m=add(r,[D]),n=add(r,T),xs=L.map(q=>sub(m,q)).filter(X=>has(add(m,X))),ys=L.map(q=>sub(n,q)).filter(Y=>has(add(n,Y))),target=sc(mul(r,H),4n*D);
  for(const X of xs)for(const Y of ys){if(eq(sub(sc(Y,D),mul(C,X)))||eq(sub(mul(T,X),mul(C,Y)))||!eq(sub(metric(X,Y),target)))continue;sites.push({i,X,Y});radii[i]++;}}
 const cap=L.map(r=>eq(sub(r,[D]))||eq(sub(r,T))?2:4);if(radii.reduce((s,n,i)=>s+Math.min(n,cap[i]),0)<12)return {valid:true,n:sites.length,hit:false};
 const adj=sites.map(()=>[]),target=L.map(q=>sc(mul(q,H),4n*D));for(let i=0;i<sites.length;i++)for(let j=0;j<i;j++){const a=sites[i],b=sites[j],q=metric(sub(a.X,b.X),sub(a.Y,b.Y));adj[i][j]=target.some(v=>eq(sub(v,q)));}
 function visit(ids,n,count){if(n>=12)return true;for(let j=0;j<ids.length&&n+ids.length-j>=12;j++){const k=ids[j],r=sites[k].i;if(count[r]>=cap[r])continue;count[r]++;const h=visit(ids.slice(j+1).filter(v=>adj[v][k]),n+1,count);count[r]--;if(h)return true;}return false;}
 return {valid:true,n:sites.length,hit:visit(sites.map((_,i)=>i),0,Array(8).fill(0))};}
module.exports={form,norms,possible,grade};
