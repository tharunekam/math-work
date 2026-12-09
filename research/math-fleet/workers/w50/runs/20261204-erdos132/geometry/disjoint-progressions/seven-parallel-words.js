/* Seven-colour parallel translates with unrestricted horizontal displacement d and
   squared center distance H. Tally positive-dimensional six-spoke word supports. */
'use strict';
const aff=(a=0,x=0,y=0)=>[a,x,y];
const add=(p,q)=>p.map((v,i)=>v+q[i]),sc=(p,k)=>p.map(v=>v*k),sub=(p,q)=>add(p,sc(q,-1));
function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b){const t=a%b;a=b;b=t;}return a;}
function prim(p){let g=p.reduce(gcd,0)||1;if((p.find(x=>x)||1)<0)g=-g;return p.map(x=>x/g);}
const mons=[];for(let d=0;d<=4;d++)for(let y=0;y<=d;y++)mons.push([d-y,y]);
const ix=(x,y)=>(x+y)*(x+y+1)/2+y;
function lift(p){return Array.from({length:15},(_,i)=>p[i]||0);}
function mul(p,q){const r=Array(15).fill(0);for(let i=0;i<p.length;i++)if(p[i])for(let j=0;j<q.length;j++)if(q[j]){
 const [x,y]=mons[i],[a,b]=mons[j];if(x+y+a+b>4)throw Error('degree overflow');r[ix(x+a,y+b)]+=p[i]*q[j];
 }return r;}
function pointOn(f,l){
 const [a,x,y]=l;for(let t=0;t<=3;t++){const d=y?y:x,X=y?t*d:-a-y*t,Y=y?-a-x*t:t*d;
 let v=0;for(let k=0;k<10;k++){const [i,j]=mons[k];v+=f[k]*X**i*Y**j*d**(3-i-j);}if(!Number.isSafeInteger(v))throw Error('inexact restriction');
 if(v)return false;}return true;
}
function grade(){
 const base=[aff(1),aff(4),...[-2,-1,0,1,2].map(k=>aff(k*k,2*k,1))],D=aff(0,1),H=aff(0,0,1),W=lift([0,0,1,-1]);
 const support=new Map(),universal=[];let isolated=0,empty=0;
 function tackle(w){
  const r=w.map(i=>i===7?null:sc(base[i],2));let e=null;
  for(const [a,b,c] of [[0,1,2],[3,4,5]]){const h=(r[a]===null?1:0)+(r[c]===null?1:0)-(r[b]===null?2:0);
   if(!h){if(r[a]===null&&r[b]===null&&r[c]===null){empty++;return;}continue;}
   const src=add(add(r[a]||aff(),r[c]||aff()),sc(r[b]||aff(),-2));e=sc(sub(aff(4),src),1/h);break;
  }
  if(w.includes(7)&&!e)throw Error('uncalibrated fresh row');
  for(let j=0;j<6;j++)if(r[j]===null)r[j]=e;
  const P=sub(r[0],r[2]),U=sub(r[1],r[4]),constraints=[
   sub(add(r[0],r[2]),add(aff(4),sc(r[1],2))),sub(add(r[3],r[5]),add(aff(4),sc(r[4],2))),
   sub(sub(P,sub(r[3],r[5])),sc(D,8))];
  let line=null;for(const q of constraints){
   if(!q[1]&&!q[2]){if(q[0]){empty++;return;}continue;}
   const norm=prim(q);if(line&&norm.join()!==line.join()){
    if(line[1]*q[2]!==line[2]*q[1])isolated++;else empty++;return;}line=norm;
  }
  const T=add(lift(add(sc(H,4),sc(U,2))),sc(mul(D,P),-1)),phi=add(mul(W,sub(mul(P,P),sc(lift(r[1]),32))),mul(T,T));
  if(phi.slice(10).some(x=>x))throw Error('uncancelled quartic');
  if(line&&!pointOn(phi,line)){isolated++;return;}
  if(!line&&!phi.slice(1).some(x=>x)&&phi[0]){empty++;return;}
  const eq=line?prim(lift(line)).slice(0,10):prim(phi).slice(0,10);
  const rec={w:w.join(''),P,T:T.slice(0,6),fresh:e};
  if(!eq.some(x=>x)){universal.push(rec);return;}
  const key=eq.join();if(!support.has(key))support.set(key,{eq,records:[]});support.get(key).records.push(rec);
 }
 const w=[];function dfs(){if(w.length===6){tackle(w);return;}for(let i=0;i<8;i++){w.push(i);dfs();w.pop();}}dfs();
 return {isolated,empty,universal,support:[...support.values()]};
}
module.exports={mons,grade};if(require.main===module)console.log(JSON.stringify(grade()));
