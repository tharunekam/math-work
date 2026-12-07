"use strict";
const {visit}=require("./exact-energy-path");
const sum=(i)=>i*(i+1)/2,squares=(i)=>i*(i+1)*(2*i+1)/6;
function context(n,L,g){
 const m=n-1;let r=0;while((r+1)*(r+2)<=L)r++;
 const caps=Array.from({length:n},()=>new Int16Array(L+1));
 function occupied(i,mask){const old=Math.max(0,i-r),v=[];for(let k=Math.max(1,i+1-r);k<=Math.min(m,i+r);k++)if(mask&(1<<(k-i-1+r)))v.push(k);return [old,v];}
 function primitive(i,mask){const [old,v]=occupied(i,mask);return sum(old)-sum(i)+v.reduce((a,b)=>a+b,0);}
 visit(n,L,(i,keys,next)=>{for(const key of next){const E=key%(L+1),mask=(key-E)/(L+1),p=primitive(i,mask);caps[i][E]=Math.max(caps[i][E],p);}for(let e=1;e<=L;e++)caps[i][e]=Math.max(caps[i][e],caps[i][e-1]);});
 const prices=Array.from({length:n},(_,i)=>Array.from({length:i},(_,e)=>e&&i<m&&i+e!==m?g.off[i]+g.off[e]-2*g.gram[i][e]:0));
 const order=prices.map(v=>v.map((_,e)=>e).filter(e=>e>0).sort((a,b)=>v[a]-v[b]||a-b));
 if(prices.some(row=>row.some(x=>!Number.isSafeInteger(x)||x<0)))throw Error("past pair price");
 function correct(i,key,p){
  const E=key%(L+1),mask=(key-E)/(L+1),[old,v]=occupied(i,mask);
  const ds=squares(old)-squares(i)+v.reduce((x,j)=>x+j*j,0),A=(E+2*i*p-ds)/2;
  if(!Number.isSafeInteger(A)||A<0||2*A>L)throw Error("past integral");
  if(!p||i===m)return 0;
  const lower=new Int16Array(i);let assigned=0,minimum=0,delta=0;
  for(let e=old+1;e<i;e++){delta+=v[e-old-1]-e;lower[e]=delta;assigned+=delta;minimum+=delta*prices[i][e];}
  if(assigned>A)throw Error("past set floor");let need=A-assigned;
  for(const e of order[i]){const room=caps[e][E]-lower[e];if(room<0)throw Error("past capacity");const a=Math.min(room,need);minimum+=prices[i][e]*a;need-=a;if(!need)break;}
  if(need!==0||!Number.isSafeInteger(2*p*minimum))throw Error("past filling");
  return 2*p*minimum;
 }
 return {correct,primitive,prices};
}
module.exports={context};
