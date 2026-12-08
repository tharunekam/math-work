/* Exact real bank for a rational squared height a/b. Only canonical local
   words surviving the characteristic-zero height identities are tried. */
'use strict';
const {grade:wordGrade}=require('./five-height-words.js');
const {run:heightList}=require('./five-height-rationals.js');
const {unions,possible,canonical}=require('./four-color-bank-cliques.js');
function G(x,y){if(x<0n)x=-x;if(y<0n)y=-y;while(y){const t=x%y;x=y;y=t;}return x;}
function key(x,v,z,d){if(!v||!z){v=0n;z=0n;}if(z===1n){x+=v;v=0n;z=0n;}
 let g=G(d,G(x,v));if(d<0n)g=-g;return [x/g,v/g,z,d/g].join(',');}
const roots=new Map();
function split(z){
 if(roots.has(z))return roots.get(z);if(!Number.isSafeInteger(z)||z<=0)throw Error('positive integral radicand overflow');
 let a=1,r=z;for(let j=2;j*j<=r;j+=(j===2?1:2)){while(r%(j*j)===0){r/=j*j;a*=j;}}
 const t=[BigInt(a),BigInt(r)];roots.set(z,t);return t;
}
function vanishes(p,a,b){let v=0n,t=1n;for(let i=p.length-1;i>=0;i--){v=v*BigInt(a)+BigInt(p[i])*t;t*=BigInt(b);}return !v;}
function grade(h,a,b,wordData=null,details=false){
 if(!wordData)wordData=wordGrade(h,true);
 const P=[[-2,0],[0,0],[2,0],[h-2,1],[h,1],[h+2,1]],pins=P.map(([x,y])=>[b*x,y]),S=a*b;
 const N=P.map(([x,y])=>b*x*x+a*y*y),old=[...new Set(P.flatMap(([x,y],j)=>P.slice(0,j).map(([u,v])=>b*(x-u)**2+a*(y-v)**2)))];
 if(old.length<5)return {h,a,b,base:old.length};
 const oldKeys=new Set(old.map(x=>key(BigInt(b*x),0n,0n,1n))),zero=key(0n,0n,0n,1n),one=key(1n,0n,0n,1n),sites=new Map();
 function put(X,Y,B,E,z,D){
  const ky=key(Y,E,z,D);if(ky===zero||ky===one)return;
  const loc=key(X,B,z,D)+'|'+ky;if(sites.has(loc))return;
  const fresh=[];for(const [u,v] of pins){const x=X-D*BigInt(u),y=Y-D*BigInt(v),s=BigInt(S);
   const k=key(x*x+s*y*y+(B*B+s*E*E)*z,2n*(x*B+s*y*E),z,D*D);
   if(k===zero)return;if(!oldKeys.has(k)&&!fresh.includes(k))fresh.push(k);if(fresh.length>3)return;
  }
  sites.set(loc,{key:loc,fresh:fresh.sort()});
 }
 function word(txt){
  const w=[...txt].map(Number),g=[-1,-1,-1,-1],lines=[];for(let j=0;j<6;j++){
   const c=Math.max(0,w[j]-4);if(g[c]<0){g[c]=j;continue;}const i=g[c];
   lines.push({A:2*(P[j][0]-P[i][0]),B:2*(P[j][1]-P[i][1]),C:N[j]-N[i]-(c?0:old[w[j]]-old[w[i]])});
  }
  const u=lines[0],v=lines.find(l=>l.A*u.B!==l.B*u.A);
  if(v){const det=u.A*v.B-v.A*u.B,X=(u.C*v.B-v.C*u.B)*a,Y=u.A*v.C-v.A*u.C;put(BigInt(X),BigInt(Y),0n,0n,0n,BigInt(a*det));return;}
  if(g[0]<0)return;const i=g[0],[x,y]=P[i],R=old[w[i]],{A,B,C}=u,F=b*A*A+a*B*B,off=C-b*A*x-a*B*y;
  const Z=a*b*(R*F-off*off);if(Z<0)return;const [f,z]=Z?split(Z):[0n,0n],D=BigInt(a*F);
  const U=BigInt(a*(b*F*x+b*A*off)),W=BigInt(a*F*y+a*B*off);
  for(const t of (Z?[1n,-1n]:[1n]))put(U,W,t*BigInt(a*B)*f,-t*BigInt(A)*f,z,D);
 }
 let n=0;for(const w of wordData.generic){word(w);n++;}
 for(const v of wordData.supports)if(vanishes(v.p,a,b))for(const w of v.words){word(w);n++;}
 const arr=[...sites.values()],masks=[...new Map(arr.map(p=>[p.fresh.join('|'),p.fresh])).values()],U=unions(masks,3),oldCanon=[...oldKeys].map(canonical),limit=h?11:9;
 const finalists=[];let maximum=0,checked=0,survive=0;for(const union of U){
  const points=arr.filter(p=>p.fresh.every(x=>union.includes(x)));maximum=Math.max(maximum,points.length);if(points.length<limit)continue;
  checked++;if(possible(points,S,new Set([...oldCanon,...union.map(canonical)]),3-union.length,limit,pins)){survive++;if(details)finalists.push({union,points});}
 }
 return {h,a,b,...(details?{finalists,pins,S,oldCanon}:{}),base:old.length,words:n,bank:arr.length,maximum,limit,checked,survive};
}
module.exports={key,split,vanishes,grade};
if(require.main===module)for(const h of [0,1]){
 const words=wordGrade(h,true);for(const [a,b] of heightList(h).rationals)console.log(JSON.stringify(grade(h,a,b,words)));
}
