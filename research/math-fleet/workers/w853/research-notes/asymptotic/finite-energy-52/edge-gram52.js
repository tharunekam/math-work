"use strict";
const {visit}=require('./exact-energy-path');
const sums=i=>i*(i+1)/2,squares=i=>i*(i+1)*(2*i+1)/6;
function context(n,L,g){
 const m=n-1;let r=0;while((r+1)*(r+2)<=L)r++;
 function used(i,key){
  const E=key%(L+1),mask=(key-E)/(L+1),old=Math.max(0,i-r),values=[];
  for(let j=Math.max(1,i+1-r);j<=Math.min(m,i+r);j++)if(mask&(1<<(j-i-1+r)))values.push(j);
  const p=sums(old)-sums(i)+values.reduce((a,j)=>a+j,0);
  return {E,old,values,p};
 }
 const caps=Array.from({length:n},()=>new Int16Array(L+1));
 visit(n,L,(i,keys,next)=>{for(const key of next){const {E,p}=used(i,key);caps[i][E]=Math.max(caps[i][E],p);}for(let k=1;k<=L;k++)caps[i][k]=Math.max(caps[i][k],caps[i][k-1]);});
 const prices=Array.from({length:n},(_,i)=>Array.from({length:i},(_,e)=>e&&i<m&&i+e!==m?g.off[i]+g.off[e]-2*g.gram[i][e]:0));
 const order=prices.map((c,i)=>c.map((_,e)=>e).filter(e=>e>0&&e<i-1).sort((a,b)=>c[a]-c[b]||a-b));
 if(prices.some(row=>row.some(c=>!Number.isSafeInteger(c)||c<0)))throw Error('pair price');
 function past(i,source){
  if(i<=1||i===m)return 0;
  const d=i-1,{E,old,values,p}=used(d,source),ds=squares(old)-squares(d)+values.reduce((s,j)=>s+j*j,0),A=(E+2*d*p-ds)/2;
  if(!Number.isInteger(A)||A<0||2*A>L)throw Error('edge past area');
  let cost=prices[i][d]*p,need=A,lower=new Int16Array(i),a=0;
  for(let e=old+1;e<d;e++){a+=values[e-old-1]-e;lower[e]=a;need-=a;cost+=a*prices[i][e];}
  if(need<0)throw Error('prefix-set floor');
  for(const e of order[i]){const room=caps[e][E]-lower[e];if(room<0)throw Error('prefix capacity');const x=Math.min(need,room);cost+=prices[i][e]*x;need-=x;if(!need)break;}
  if(need||!Number.isSafeInteger(cost))throw Error('prefix minimum');return cost;
 }
 function layer(i,keys,next,edges,num=3,den=5){
  const pasts=Float64Array.from(keys,k=>past(i,k)),P=Int16Array.from(next,k=>used(i,k).p),out=new Int32Array(edges.length/3);
  if(i===m)return out;
  const bot=2*num*n*n;
  for(let e=0;e<edges.length;e+=3){
   const p=P[edges[e+1]],s=g.diagTwice[i]*p*p+L*g.off[i]*p-2*p*pasts[edges[e]],top=den*s,h=Math.ceil(top/bot);
   if(!Number.isSafeInteger(top)||Math.abs(h)>=2**31||BigInt(h)*BigInt(bot)<BigInt(top))throw Error('edge reward rounding');out[e/3]=h;
  }
  return out;
 }
 return {past,used,prices,layer};
}
module.exports={context};
