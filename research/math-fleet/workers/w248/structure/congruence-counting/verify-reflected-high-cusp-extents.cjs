'use strict';
const {evenReflected,reflected}=require('./reflected-odd-terminal.cjs');
const mul=([a,b,c,d],[e,f,g,h])=>[a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h],iv=([a,b,c,d])=>[d,-b,-c,a];
function diameterCheck(K,cap,limit,wc){const cache=new Map(),roots={},counts={},samples=[];let tested=0,passing=0;
 function height(A){const k=A.join();if(!cache.has(k))cache.set(k,wc(A).projectiveHeight);return cache.get(k);}
 const y=(K%2?reflected:evenReflected)(K,cap,{shapes:true,onShape:({size,A})=>{const hs=A.map(height),r=Math.max(...hs);roots[[size,r]]=(roots[[size,r]]||0)+1;counts[size]=(counts[size]||0)+1;let diam=0;
 for(let i=0;i<K;i++)for(let j=i+1;j<K;j++){if(hs[i]+hs[j]<limit)continue;tested++;diam=Math.max(diam,height(mul(iv(A[i]),A[j])));}
 if(diam>=limit){passing++;if(!samples.length)samples.push({size,diam,A});}}});
 return {K,cap,limit,counts,rootRadii:roots,rows:y.rows,tested,passing,examples:samples};}
function isolatedCheck(K,cap){const can=a=>a.find(x=>x)<0?a.map(v=>-v):a,marks=[[1,0,0,1],[0,1,-1,0],[1,1,0,1],[1,-1,0,1]],gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 function congruent(a,b){for(const s of [1,-1]){let g=0;for(let j=0;j<4;j++){g=gcd(g,a[j]-s*b[j]);if(g&&g<1341)break;}if(!g||g>=1341)return true;}return false;}
 let allMaps=0,passing=0;const census={},relativeRotations={};const z=(K%2?reflected:evenReflected)(K,cap,{shapes:true,onShape:({size,A})=>{census[size]=(census[size]||0)+1;
 const U=[...new Map(A.flatMap(x=>marks.map(y=>{const v=can(mul(x,y));return [v.join(),v];}))).values()];if(U.length!==size)throw Error('physical right size');const b=cap-size,maps=new Map();
 for(const x of A.slice(0,b+1))for(const y of U){const v=can(mul(y,iv(x)));maps.set(v.join(),v);}allMaps+=maps.size;for(const h of maps.values()){const tr=Math.abs(h[0]+h[3]);if(tr&&tr<1341)continue;relativeRotations[size]=(relativeRotations[size]||0)+1;let misses=0;for(const x of A){const v=mul(h,x);if(!U.some(y=>congruent(v,y))&&++misses>b)break;}if(misses<=b)passing++;}}});
 return {K,cap,census,relativeRotations,allMaps,passing};}
module.exports={diameterCheck,isolatedCheck};