'use strict';
// All affine forms have variable order (1,a,b,c); retained palette lengths
// are scaled by two so half an opposite-pair sum has integer coefficients.
const zero=[0,0,0,0],old=[[4,0,0,0],[2,1,0,0],[2,-1,0,0],[2,0,1,0],[2,0,-1,0],[2,0,0,1],[2,0,0,-1]];
const add=(a,b)=>a.map((v,i)=>v+b[i]),sub=(a,b)=>a.map((v,i)=>v-b[i]),sc=(a,k)=>a.map(x=>x*k),key=v=>v.join(','),eq=(a,b)=>key(a)===key(b);
const uniq=a=>[...new Map(a.map(v=>[key(v),v])).values()],gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
function prim(a){let g=a.reduce(gcd,0);if(!g)return a;if(a.find(x=>x)!==Math.abs(a.find(x=>x)))g=-g;return a.map(x=>x/g)}
function forms(){
 const extra=[[2,0,0,0]],pairs=[];
 for(let i=0;i<7;i++)for(let j=0;j<=i;j++){
  const t=add(old[i],old[j]);pairs.push([i,j,t]);extra.push(t);for(const z of old)extra.push(sc(sub(t,z),2));
 }
 const planes=[];
 for(let i=0;i<pairs.length;i++)for(let j=0;j<i;j++){
  const [a,b,u]=pairs[i],[c,d,v]=pairs[j];if([a,b].some(x=>x===c||x===d))continue;
  const f=prim(sub(u,v));if(f.slice(1).some(n=>n))planes.push(f);
 }
 return {extra:uniq(extra),planes:uniq(planes)};
}
function modPlane(x,h){
 const i=h.findIndex((v,k)=>k&&v);return sub(sc(x,h[i]),sc(h,x[i]));
}
function match(vals,unit){
 const f=new Map();
 for(let i=0;i<vals.length;i++)for(let j=0;j<=i;j++){
  const z=add(vals[i],vals[j]);
  if(eq(z,sc(unit,4))||eq(z,sc(unit,2)))continue; // pin circle and center
  const k=key(z);f.set(k,1+(f.get(k)||0));
 }
 return [...f.values()].reduce((n,k)=>n+k*(k-1)*(k-2)/6,0);
}
function rankOne(){
 const {planes,extra}=forms(),result=[];
 for(const h of planes){
   const mod=x=>modPlane(x,h),unit=mod([2,0,0,0]),o=old.map(v=>mod(sc(v,2)));
   if(uniq(o).length<7||o.some(x=>eq(x,zero)))continue;
   for(const e of extra){
    const vals=uniq([...o,mod(e)]);const count=match(vals,unit);
    if(count>=5)result.push({h,e,count});
   }
 }
 return {allPlanes:planes.length,allExtra:extra.length,result};
}
module.exports={old,zero,add,sub,sc,key,eq,uniq,prim,forms,modPlane,match,rankOne};
