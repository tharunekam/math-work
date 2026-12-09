'use strict';
const {trim,add,sub,mul,scale,square,gcdInt,primitive,gcd,quotient,radical,key,S,one,q,anchors,palette}=require('./polynomial.js');
const pins=anchors(), old=palette();
function divideRaw(a,b){
 if(!b.length)throw Error('zero polynomial divisor');
 const result=Array(Math.max(0,a.length-b.length+1)).fill(0n);
 while(a.length>=b.length){const k=a.length-b.length,p=a.at(-1)/b.at(-1);
  if(p*b.at(-1)!==a.at(-1))throw Error('integral divisor expected');result[k]=p;
  a=sub(a,[...Array(k).fill(0n),...scale(b,p)]);}
 if(a.length)throw Error('nonexact cancellation');return trim(result);
}
function normalize(x,y,h){
 let common=gcd(gcd(x,y),h);
 if(common.length>1)[x,y,h]=[x,y,h].map(v=>divideRaw(v,common));
 let d=[...x,...y,...h].reduce(gcdInt,0n)*(h.at(-1)<0n?-1n:1n);
 return [x,y,h].map(v=>v.map(z=>z/d));
}
function identical(a,b){return a.join(',')===b.join(',');}
function keyPoint(p){return p.map(a=>a.join(',')).join('/');}
function spoke(p,i){const [x,y,h]=p,[a,b]=pins[i];return q(sub(x,mul(h,a)),sub(y,mul(h,b)));}
function exclusions(){
 let f=one;
 const unique=new Map();
 for(let i=0;i<old.length;i++){unique.set(key(old[i]),old[i]);for(let j=0;j<i;j++)unique.set(key(sub(old[i],old[j])),sub(old[i],old[j]));}
 for(const g of unique.values())if(g.length>1)f=mul(f,g);
 return radical(f);
}
const bad=exclusions();
function after(f,g){return quotient(f,gcd(f,g));}
function sqrtPoly(f){
 f=trim(f);if(!f.length)return [];if((f.length%2)===0)throw Error('odd square degree');
 const d=(f.length-1)/2, a=Array(d+1).fill(0n);
 for(let c=0n;c*c<=f.at(-1);c++)if(c*c===f.at(-1)){a[d]=c;break;}
 if(!a[d])throw Error('not a square');
 for(let i=d-1;i>=0;i--){const n=(f[d+i]||0n)-(square(a)[d+i]||0n);
  a[i]=n/(2n*a[d]);if(a[i]*2n*a[d]!==n)throw Error('square coefficient');}
 if(!identical(square(a),f))throw Error('square check');return a;
}
function physicalSupports(){
 const supports=new Map(), perms=[],generic=new Map(),probed=new Map();
 let tested=0,calibrated=0,sideIdentities=0;
 const pinKeys=new Set(pins.map(([x,y])=>keyPoint([x,y,one])));
 const named=([x,y])=>pins.findIndex(([a,b])=>identical(x,a)&&identical(y,b));
 for(const perm of [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]){
  perms.push(pins.map(([x,y])=>{const z=[sub(sub(one,x),y),x,y];
   return named([z[perm[1]],z[perm[2]]]);}));
 }
 if(perms.some(p=>new Set(p).size!==9||p.includes(-1)))throw Error('D3 pin action');
 function support(f){
  if(f.length<=1)return;f=after(radical(f),bad);if(f.length>1)supports.set(key(f),f.map(String));
 }
 function allowed(p,f){
  if(f.length<=1)return;
  const h2=square(p[2]),base=old.map(v=>mul(v,h2)),words=pins.map((_,i)=>spoke(p,i));
  function split(f){
   const seen=base.slice();
   for(const x of words){let matched=false;
    for(const y of seen){const e=sub(x,y);
     if(e.length===0){matched=true;break;}
     const a=gcd(f,e);
     if(a.length===f.length){matched=true;break;}
     if(a.length>1){split(a);split(quotient(f,a));return;}
    }
    if(!matched){seen.push(x);if(seen.length>9)return;}
   }
   support(f);
  }
  split(f);
 }
 function test(p,condition){
  p=normalize(...p);const pk=keyPoint(p);if(pinKeys.has(pk))return;
  const tag=pk+';'+key(condition);if(probed.has(tag))return;probed.set(tag,1);calibrated++;
  if(condition.length){
   let f=after(after(radical(condition),bad),p[2]);
   if(f.length>1)allowed(p,f);return;
  }
  const h2=square(p[2]),labels=old.map(c=>mul(c,h2)),novel=[];
  for(let i=0;i<9;i++){
   const w=spoke(p,i);if(!labels.some(z=>identical(z,w))&&!novel.some(z=>identical(z,w)))novel.push(w);
  }
  if(novel.length<=3){
   for(const perm of [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]){
    const z=[sub(sub(p[2],p[0]),p[1]),p[0],p[1]];
    const x=normalize(z[perm[1]],z[perm[2]],p[2]);generic.set(keyPoint(x),x.map(poly=>poly.map(String)));
   }
   return;
  }
  const seen=new Set();
  for(let i=0;i<4;i++)for(const z of [...labels,...novel.slice(0,i)]){
   const e=sub(novel[i],z),f=after(after(radical(e),bad),p[2]);
   if(f.length>1&&!seen.has(key(f))){seen.add(key(f));allowed(p,f);}
  }
 }
 const tripleOrbits=[];
 for(let i=0;i<9;i++)for(let j=i+1;j<9;j++)for(let k=j+1;k<9;k++){
  const pattern=[i,j,k].join(',');
  if(perms.some(p=>[p[i],p[j],p[k]].sort((a,b)=>a-b).join(',')<pattern))continue;
  tripleOrbits.push([i,j,k]);
  const [a,b]=pins[i],u=sub(pins[j][0],a),v=sub(pins[j][1],b),w=sub(pins[k][0],a),z=sub(pins[k][1],b);
  const A=add(scale(u,2),v),B=add(u,scale(v,2)),C=add(scale(w,2),z),D=add(w,scale(z,2));
  const U=q(u,v),W=q(w,z),det=sub(mul(A,D),mul(B,C));
  if(det.length){
   support(det);
   function reconstruct(f,g,h){
    const h1=add(U,sub(f,g)),h2=add(W,sub(f,h));
    return [add(mul(a,det),sub(mul(D,h1),mul(B,h2))),add(mul(b,det),sub(mul(A,h2),mul(C,h1))),det];
   }
   test(reconstruct([],[],[]),[]);
   for(const r of old)for(const s of old)for(const t of old){
    tested++;
    const p=reconstruct(r,s,t),E=sub(spoke(p,i),mul(r,square(det)));
    test(p,E);
   }
  }else{
   // Each identically collinear triple comes from one of the triangle's sides.
   const ux=u.length?u:v, wx=u.length?w:z;
   for(const r of old)for(const s of old)for(const t of old){
    const h=add(U,sub(r,s)),h2=add(W,sub(r,t)),equal=sub(mul(wx,h),mul(ux,h2));
    if(equal.length){support(equal);continue;}
    sideIdentities++;
    const root=sqrtPoly(scale(sub(scale(mul(U,r),4),square(h)),3)),den=scale(U,6);
    for(const sign of [1,-1]){
     const f=scale(root,sign),x=sub(add(mul(den,a),scale(mul(h,u),3)),mul(B,f));
     const y=add(add(mul(den,b),scale(mul(h,v),3)),mul(A,f));
     const p=[x,y,den];
     if([r,s,t].some((L,n)=>sub(spoke(p,[i,j,k][n]),mul(L,square(den))).length))throw Error('collinear radii');
     test(p,[]);
    }
   }
  }
 }
 return {tripleOrbits,tested,calibrated,sideIdentities,forbidden:bad.map(String),generic:[...generic.values()],supports:[...supports.values()]};
}
module.exports={physicalSupports,normalize,keyPoint,spoke,after};
if(require.main===module)console.log(JSON.stringify(physicalSupports()));
