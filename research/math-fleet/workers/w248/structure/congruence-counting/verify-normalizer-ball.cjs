'use strict';
function exposedPotential(){
 const node=[{h:0,s:false},{h:0,s:true},{h:1,s:false},{h:2,s:false}];
 const states=Array.from({length:256},(_,s)=>[s>>6,(s>>4)&3,(s>>2)&3,s&3]);
 const id=(a,b,c,d)=>64*a+16*b+4*c+d;
 const star=states.map(([a,...neighbors])=>{
   const A=node[a],heights=neighbors.map(b=>node[b].h),hi=Math.max(...heights),lo=Math.min(...heights);
   if(hi>A.h+1||lo<A.h-1||(a!==0&&A.h<2&&hi!==A.h+1))return null;
   const covered=A.s||neighbors.some(b=>node[b].s);
   return 4*Number(covered)-7*Number(A.s);
 });
 const choices=states.map(([a,b,x,y])=>{const out=[];for(const [c,d,e,f] of states){
  const w=star[id(a,b,x,f)],v=star[id(b,a,y,c)];if(w===null||v===null)continue;
  out.push([id(c,d,b,e),id(e,f,d,a),w+v]);
 }return out;});
 let old=states.map(([a,b,x,y])=>!a&&!b?4*(Number(node[x].s)+Number(node[y].s)):Infinity);
 for(let depth=1;depth<=40;depth++){
  const next=choices.map(cs=>{let best=Infinity;for(const [l,r,c] of cs)best=Math.min(best,old[l]+old[r]+c);return best;});
  if(next.every((v,i)=>v===old[i])){
   if(next[0]!==0)throw Error('negative score in the empty exterior');
   return {depth,states:256,transitions:choices.reduce((a,c)=>a+c.length,0),minimumRoot:next[0]};
  }
  old=next;
 }
 throw Error('finite potential failed to stabilize');
}
function normalizerTests(){
 const mul=([a,b,c,d],[e,f,g,h])=>[a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h],I=[1,0,0,1],S=[0,-1,1,0],T=[1,1,0,1],D=[1,0,0,-1];
 const det=m=>m[0]*m[3]-m[1]*m[2],inv=([a,b,c,d])=>{const k=a*d-b*c;return[d/k,-b/k,-c/k,a/k]},trace=m=>m[0]+m[3];
 const V=[1,-1,0,1],seen=new Map([[I.join(),I]]);let frontier=[I];
 for(let i=0;i<9;i++){let next=[];for(let a of frontier)for(let b of [S,T,V]){let m=mul(a,b),k=m.join();if(!seen.has(k)){seen.set(k,m);next.push(m);}}frontier=next;}
 let checked=0;for(let h of seen.values())for(let o of [I,D]){
  const M=mul(o,h),u=mul(mul(inv(M),S),M),v=mul(mul(inv(M),T),M);
  if(Math.abs(det(M))!==1||trace(u)!==0||trace(v)!==2||trace(mul(u,v))!==1)throw Error('integral conjugation triple');checked++;
 }
 return checked;
}
if(require.main===module)console.log({exposure:exposedPotential(),conjugations:normalizerTests()});
module.exports={exposedPotential,normalizerTests};
