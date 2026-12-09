/* Complete rational observer bank when seven or eight colours are already fixed.
   Every candidate is the intersection determined by three known noncollinear
   spokes, or the circumcentre of three equally new noncollinear spokes. */
'use strict';
const {chart}=require('./six-number-field.js');
const {primes}=require('./five-height-residue.js');
function pow(a,k,p){let v=1;while(k){if(k%2)v=v*a%p;a=a*a%p;k=Math.floor(k/2);}return v;}
function grade(shape){
 const g=chart(shape),{F,k,m,D,P,N,old}=g,{add,sub,mul,sc,div,sq,is0,zero}=F,M=old.length;
 if(M!==7&&M!==8)throw Error('seven or eight pinned colours required');
 const det=(a,b)=>sub(mul(a[0],b[1]),mul(a[1],b[0])),diff=(a,b)=>a.map((x,i)=>sub(x,b[i])),nm=v=>add(add(sq(v[0]),sc(mul(k,mul(v[0],v[1])),2)),mul(m,sq(v[1])));
 const triples=[];for(let h=2;h<6;h++)for(let j=1;j<h;j++)for(let i=0;i<j;i++){
  const A=diff(P[j],P[i]).map(x=>sc(x,2)),B=diff(P[h],P[i]).map(x=>sc(x,2)),d=det(A,B);
  if(!is0(d))triples.push({i,j,h,A,B,d});}
 let mk;for(const p of primes){const mod=a=>(a%p+p)%p;
  for(let t=0;t<p;t++){
   if(shape.p.reduceRight((n,a)=>mod(n*t+a),0))continue;
   let bad=false;const ev=x=>{const den=Number(x.at(-1)%BigInt(p));if(!den){bad=true;return 0;}
    return x.slice(0,-1).reduceRight((n,a)=>mod(n*t+Number(a%BigInt(p))),0)*pow(mod(den),p-2,p)%p;};
   const os=old.map(ev),w=ev(D);if(bad||!w||os.includes(0)||new Set(os).size!==M||triples.some(a=>!ev(a.d))||bad)continue;
   mk={p,t,ev,mod,w,os};break;
  }if(mk)break;
 }if(!mk)throw Error('no good residue');const {p,t,ev,mod,w,os}=mk,ko=ev(k),mm=ev(m),pin=P.map(v=>v.map(ev)),nn=N.map(ev),inW=pow(w,p-2,p),oldRes=new Set(os);
 const known=new Set(old.map(x=>x.join())),pts=new Map(),entries=[],hue=[];
 function solve(a,labels){
  const {i,j,h,A,B,d}=a,C1=sub(sub(N[j],N[i]),labels?sub(old[labels[1]],old[labels[0]]):zero),C2=sub(sub(N[h],N[i]),labels?sub(old[labels[2]],old[labels[0]]):zero),
  K=div(sub(mul(C1,B[1]),mul(C2,A[1])),d),T=div(sub(mul(C2,A[0]),mul(C1,B[0])),d);
  const x=div(sub(mul(m,K),mul(k,T)),D),y=div(sub(T,mul(k,K)),D),v=[x,y],key=v.map(q=>q.join()).join('|');
  if(pts.has(key))return;
  if([0,3].some(i=>is0(det(diff(v,P[i]),diff(P[i+1],P[i])))))return;
  const vals=P.map(q=>nm(diff(v,q)));if(vals.some(is0))return;
  const n=[...new Set(vals.map(v=>v.join()).filter(q=>!known.has(q)))];if(n.length>8-M)return;
  pts.set(key,true);entries.push(v);hue.push(n[0]||'');
 }
 let tested=0;const normMod=(x,y)=>mod(x*x%p+mod(2*ko*x)*y+mod(mm*y)*y);
 for(const a of (M===8?triples.slice(0,1):triples)){
  const {i,j,h}=a,A=a.A.map(ev),B=a.B.map(ev),inv=pow(ev(a.d),p-2,p);
  function tryCase(L){
   tested++;const ca=mod(nn[j]-nn[i]-(L?os[L[1]]-os[L[0]]:0)),cb=mod(nn[h]-nn[i]-(L?os[L[2]]-os[L[0]]:0));
   const K=mod(ca*B[1]-cb*A[1])*inv%p,T=mod(cb*A[0]-ca*B[0])*inv%p,x=mod(mm*K-ko*T)*inW%p,y=mod(T-ko*K)*inW%p;
   const val=pin.map(([u,v])=>normMod(mod(x-u),mod(y-v)));
   if(L&&val[i]!==os[L[0]])return;if(new Set(val.filter(v=>!oldRes.has(v))).size>8-M)return;solve(a,L);
  }
  for(let i=0;i<M;i++)for(let j=0;j<M;j++)for(let k=0;k<M;k++)tryCase([i,j,k]);
  if(M===7)tryCase(null);
 }
 const G=[...new Set(['',...hue])],dist=entries.map((v,j)=>entries.slice(0,j).map(u=>nm(diff(v,u)).join()));let max=0,survive=0,tests=0;
 const all=P.concat(entries),n=all.length,cache=new Map();
 function col(i,j,k){const slot=(i*n+j)*n+k;if(!cache.has(slot))cache.set(slot,is0(det(diff(all[i],all[k]),diff(all[j],all[k]))));return cache.get(slot);}
 for(const g of G){const ix=[];for(let i=0;i<hue.length;i++)if(!hue[i]||hue[i]===g)ix.push(i);max=Math.max(max,ix.length);
  if(ix.length<11)continue;tests++;
  function dfs(sel,j,extra){
   if(sel.length>=11)return true;
   for(;j<ix.length;j++){if(sel.length+ix.length-j<11)return false;
    const v=ix[j];let z=extra,ok=true;for(const i of sel){
     const e=dist[v][i];if(known.has(e)||e===g||e===z)continue;
     if(z||g||M===8){ok=false;break;}z=e;
    }if(!ok)continue;
    const prev=[0,1,2,3,4,5,...sel.map(k=>k+6)];for(let k=1;k<prev.length&&ok;k++)for(let l=0;l<k&&ok;l++)if(col(prev[k],prev[l],v+6)){
     for(let b=0;b<l;b++)if(col(prev[k],prev[l],prev[b])){ok=false;break;}}
    if(ok&&dfs([...sel,v],j+1,z))return true;
   }return false;
  }if(dfs([],0,''))survive++;
 }
 return {id:shape.id,f:shape.p,colors:M,p,t,tested,bank:entries.length,max,tests,survive};
}
module.exports={grade};
