'use strict';
function integers(){
 function trim(p){while(p.length&&p.at(-1)===0n)p.pop();return p;}
 const Z=[],I=[1n],add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n))),
 neg=a=>a.map(x=>-x),sub=(a,b)=>add(a,neg(b)),scale=(a,c)=>trim(a.map(x=>x*BigInt(c)));
 function mul(a,b){if(!a.length||!b.length)return [];const v=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)v[i+j]+=a[i]*b[j];return trim(v);}
 function igcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a;}
 function primitive(a){if(!a.length)return [];const g=a.reduce(igcd,0n)*(a.at(-1)<0n?-1n:1n);return a.map(x=>x/g);}
 function gcd(a,b){while(b.length>1){let r=a.slice();while(r.length>=b.length){const l=r.length-b.length,s=r.at(-1),t=b.at(-1);
          const g=igcd(s,t);r=r.map(x=>x*(t/g));for(let i=0;i<b.length;i++)r[l+i]-=(s/g)*b[i];trim(r);
        }a=b;b=primitive(r);}
   return b.length?[1n]:primitive(a);
 }
 function quotient(a,b){if(!b.length)throw Error('zero divisor');if(!a.length)return [];let r=a.slice(),res=Array(a.length-b.length+1).fill(0n);
   while(r.length>=b.length){let k=r.length-b.length,v=r.at(-1)/b.at(-1);if(r.at(-1)!==v*b.at(-1))throw Error('nonintegral exact quotient');
     res[k]=v;for(let j=0;j<b.length;j++)r[j+k]-=v*b[j];trim(r);
   }if(r.length)throw Error('inexact polynomial quotient');return trim(res);
 }
 function squarefree(a){if(a.length<2)return primitive(a);const g=gcd(a,trim(a.slice(1).map((x,i)=>x*BigInt(i+1))));return quotient(primitive(a),g);}
 function isqrt(x){if(x<0n)return null;if(x===0n)return 0n;let n=1n<<BigInt((x.toString(2).length+1)>>1);
  for(;;){const m=(n+x/n)/2n;if(m>=n)break;n=m;}return n*n===x?n:null;
 }
 function sqrtPoly(a){if(!a.length)return [];if(a.length%2===0)return null;
   const h=(a.length-1)/2,lead=isqrt(a.at(-1));if(lead===null)return null;
   const r=Array(h+1).fill(0n);r[h]=lead;
   for(let k=h-1;k>=0;k--){const v=a[k+h]-(mul(r,r)[k+h]||0n),d=2n*lead;if(v%d)return null;r[k]=v/d;}
   return sub(mul(r,r),a).length?null:r;
 }
 return {Z,I,trim,add,neg,sub,scale,mul,primitive,gcd,quotient,squarefree,sqrtPoly};
}
const pp=integers(),{Z,I,add,neg,sub,scale,mul,primitive,gcd,quotient,squarefree,sqrtPoly}=pp;
const old=[[1n,-3n,3n],[1n,0n,3n],I,[0n,0n,3n],[1n,3n,3n]];
const pins=[];for(const [a,b] of [[0,0],[1,0],[0,1]])for(const [u,v] of [[0,0],[1,1],[-1,2]])pins.push([pp.trim([BigInt(a),BigInt(u)]),pp.trim([BigInt(b),BigInt(v)])]);
const vsub=(a,b)=>[sub(a[0],b[0]),sub(a[1],b[1])];
const q=v=>add(add(mul(v[0],v[0]),mul(v[0],v[1])),mul(v[1],v[1]));
const dot=(v,w)=>add(mul(add(scale(v[0],2),v[1]),w[0]),mul(add(v[0],scale(v[1],2)),w[1]));
function generator(g,sites=pins){
 const pins=sites;
 const [i,j,k,f,hue]=g.args;const P=pins[i],V=vsub(pins[j],P),S=q(V);
 if(g.kind==='cross'){
    const M=pins[k],N=pins[f],W=vsub(N,M),a=add(scale(V[0],2),V[1]),b=add(V[0],scale(V[1],2)),c=add(scale(W[0],2),W[1]),d=add(W[0],scale(W[1],2));
    const D=sub(mul(a,d),mul(b,c));if(!D.length)return null;
    const h=sub(q(pins[j]),q(P)),w=sub(q(N),q(M)),x=sub(mul(h,d),mul(b,w)),y=sub(mul(a,w),mul(h,c)),D2=mul(D,D);
    const rows=[...pins.map(T=>[q([sub(x,mul(T[0],D)),sub(y,mul(T[1],D))]),Z]),...old.map(c=>[mul(c,D2),Z])];
    return {rows,H:Z,den:D,coord:[x,y],direction:[Z,Z]};
 }
 if(g.kind==='center'){
    const W=vsub(pins[k],P),a=add(scale(V[0],2),V[1]),b=add(V[0],scale(V[1],2)),c=add(scale(W[0],2),W[1]),d=add(W[0],scale(W[1],2));
    const D=sub(mul(a,d),mul(b,c));if(!D.length)return null;
    const R=q(W),x=add(mul(P[0],D),sub(mul(S,d),mul(b,R))),y=add(mul(P[1],D),sub(mul(a,R),mul(S,c)));
    const D2=mul(D,D);
    const rows=[...pins.map(T=>[q([sub(x,mul(T[0],D)),sub(y,mul(T[1],D))]),Z]),...old.map(c=>[mul(c,D2),Z])];
    return {rows,H:Z,den:D,coord:[x,y],direction:[Z,Z]};
 }
 const O=g.kind==='pair'?P:pins[k],h=g.kind==='pair'?add(sub(old[f],old[hue]),S):sub(S,dot(vsub(O,P),V));
 const J=[neg(add(V[0],scale(V[1],2))),add(scale(V[0],2),V[1])],D=scale(S,6),H=scale(sub(scale(mul(S,old[f]),4),mul(h,h)),3);
 const rows=[...pins.map(T=>{const W=vsub(O,T);return [add(mul(D,add(old[f],q(W))),scale(mul(h,dot(W,V)),3)),dot(W,J)];}),...old.map(c=>[mul(c,D),Z])];
 return {rows,H,den:D,coord:[add(mul(D,O[0]),scale(mul(h,V[0]),3)),add(mul(D,O[1]),scale(mul(h,V[1]),3))],direction:J};
}
function descriptors(){
 const result=[];
 // Cyclically rotate both equilateral summands to select one representative per orbit.
 const rot=i=>3*((Math.floor(i/3)+1)%3)+(i%3+1)%3;
 function addRep(kind,args){
   const sorted=(xs)=>{let [i,j,k,f,g]=xs;if(kind==='center'){[i,j,k]=[i,j,k].sort((a,b)=>a-b);}
     else if(i>j){[i,j]=[j,i];if(kind==='pair')[f,g]=[g,f];}return [i,j,k,f,g];};
   const spin=([i,j,k,f,g])=>sorted([rot(i),rot(j),k>=0?rot(k):k,f,g]);
   const key=xs=>xs.join(',');const x=sorted(args),y=spin(x),z=spin(y);
   if(key(x)<=key(y)&&key(x)<=key(z))result.push({kind,args:x});
 }
 for(let i=0;i<9;i++)for(let j=i+1;j<9;j++){
   for(let k=j+1;k<9;k++)addRep('center',[i,j,k,-1,-1]);
   for(let f=0;f<5;f++)for(let v=0;v<5;v++)addRep('pair',[i,j,-1,f,v]);
   for(let k=0;k<9;k++)for(let f=0;f<5;f++)addRep('mixed',[i,j,k,f,-1]);
 }
 return result;
}
function partitions(n,events,accept){
 let parents=Array.from({length:n},(_,i)=>i);function find(x){while(x!==parents[x])x=parents[x];return x;}
 for(const [i,j,...d] of events)if(accept(d)){const a=find(i),b=find(j);if(a!==b)parents[a]=b;}
 return Array.from({length:n},(_,i)=>find(i));
}
function specialization(g,cache,sites=pins){
 const shape=generator(g,sites);if(!shape)return {generic:[],factors:[]};
 const {rows,H}=shape,sqr=sqrtPoly(H),n=rows.length;
 const branches=sqr===null?[null]:sqr.length?[sqr,neg(sqr)]:[Z];
 const generic=[],factors=new Map();
 const gcdMemo=(p,q)=>{let a=p.join(','),b=q.join(',');if(a>b)[a,b]=[b,a];const k=a+';'+b;if(!cache.has(k))cache.set(k,gcd(p,q));return cache.get(k);};
 for(const r of branches){
   let events=[];
   for(let i=0;i<n;i++)for(let j=0;j<i;j++){
     const a=sub(rows[i][0],rows[j][0]),b=sub(rows[i][1],rows[j][1]);
     const e=r!==null?add(a,mul(b,r)):sub(mul(a,a),mul(H,mul(b,b)));
     events.push([i,j,e.length?squarefree(e):[]]);
   }
   const parts=partitions(n,events,([p])=>!p.length),reps=[...new Set(parts)];
   if(reps.length<=9){generic.push(r===null?'both':r.join(','));continue;}
   const repSet=new Set(reps.slice(0,10));
   let pool=new Map();
   for(const [i,j,q] of events)if(repSet.has(i)&&repSet.has(j)&&q.length>1)pool.set(q.join(','),q);
   const trigs=[...new Map(events.filter(e=>e[2].length>1).map(e=>[e[2].join(','),e[2]])).values()];
   for(const e of trigs){
     const next=new Map();for(const t of pool.values()){
       const g=gcdMemo(t,e);
       if(g.length>1&&g.length<t.length){const h=quotient(t,g);next.set(g.join(','),g);next.set(h.join(','),h);}
       else next.set(t.join(','),t);
     }pool=next;
   }
   for(const q of pool.values()){
     const can=partitions(n,events,([t])=>!t.length||(t.length>=q.length&&gcdMemo(q,t).length===q.length));
     if(new Set(can).size<=9)factors.set(q.join(','),q);
   }
 }
 return {generic,factors:[...factors.keys()]};
}
module.exports={pp,old,pins,q,vsub,generator,descriptors,specialization};
