/* Six-colour rank-four continuous flats of a pair of disjoint progressions.
   The pin coordinates are fixed in an oblique basis with Gram matrix ((1,Z),(Z,R)).
   Z,R are affine in the free parameter. Numeric identity tests use four integer samples
   for polynomials of degree at most three, with all intermediate integers checked. */
'use strict';
const {unions}=require('./four-color-bank-cliques.js');
const charts=[
 [[0,1],[-12,8]],[[0,1],[0,8]],[[2,0],[0,1]],[[3,0],[0,1]],
 [[0,1],[0,4]],[[0,1],[12,4]],[[0,1],[4,0]],[[0,1],[16,0]]
];
const P=[[-2,0],[0,0],[2,0],[-2,1],[0,1],[2,1]];
const at=(p,s)=>p[0]+p[1]*s;
function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b){const t=a%b;a=b;b=t;}return a;}
function frac(n,d){const g=gcd(n,d)*(d<0?-1:1);return n/g+'/'+(d/g);}
function power(a,n,p){let t=1;while(n){if(n%2)t=t*a%p;a=a*a%p;n=Math.floor(n/2);}return t;}
function grade(id,prime=10007,special=19){
 const [Z,R]=charts[id],samples=[0,1,2,3],zz=s=>at(Z,s),rr=s=>at(R,s),W=s=>rr(s)-zz(s)**2;
 function norm(x,y){return [x*x+2*x*y*Z[0]+y*y*R[0],2*x*y*Z[1]+y*y*R[1]];}
 const N=P.map(p=>norm(...p)),oldMap=new Map();for(let j=0;j<6;j++)for(let i=0;i<j;i++){
  const q=norm(P[j][0]-P[i][0],P[j][1]-P[i][1]);oldMap.set(q.join(),q);
 }
 const old=[...oldMap.values()];if(old.length!==6)throw Error('unexpected six-color chart');
 const scalar=x=>(x%prime+prime)%prime,inv=x=>power(scalar(x),prime-2,prime);
 const s=special,z=scalar(zz(s)),r=scalar(rr(s)),w=scalar(W(s));if(!w)throw Error('degenerate reduction');
 const oldResid=new Set(old.map(p=>scalar(at(p,s))));if(oldResid.size!==6||oldResid.has(0))throw Error('base-color collision');
 const G=new Map(),circle=new Map();let words=0,linearPossible=0;
 function decide(labels){
  words++;const group=[-1,-1,-1],L=[],nums=[0,0,0];
  for(let j=0;j<6;j++){
   const k=Math.max(0,labels[j]-5);nums[k]++;if(group[k]<0){group[k]=j;continue;}
   const i=group[k],a=2*(P[j][0]-P[i][0]),b=2*(P[j][1]-P[i][1]);
   const C=N[j].map((x,t)=>x-N[i][t]-(k?0:old[labels[j]][t]-old[labels[i]][t]));L.push({a,b,C});
  }
  const u=L[0],v=L.find(l=>l.a*u.b!==l.b*u.a);
  if(!v){
   if(group[0]<0)return;
   if(L.some(l=>l.C.some((c,j)=>u.a?c*u.a!==u.C[j]*l.a:c*u.b!==u.C[j]*l.b)))return;
   if(u.b||nums[0]!==3)return; // Other ranks have an equidistant triple or two unequal collinear bisectors.
   const i=group[0],[k,j]=P[i],a=u.a,C=u.C,rad=old[labels[i]],p=s=>at(C,s)/a;
   const J=t=>a*a*at(rad,t)-(at(C,t)-a*(k+j*zz(t)))**2;
   const ck=C.map(v=>frac(v,a)).join()+':'+j+':'+[0,1,2].map(t=>frac(J(t),a*a)).join();
   if(!circle.has(ck)){const pp=scalar(at(C,s))*inv(a)%prime,jj=scalar(J(s))*inv(a*a)%prime,radic=jj*w%prime;
    const vr=power(radic,(prime+1)/4,prime),imag=vr*vr%prime!==radic;
    const candidates=[];for(const sg of [1,-1]){
     const hues=P.map(([x,y])=>{const U=scalar((pp-x-y*z)**2+(j-y)**2*w+jj),V=scalar(2*(j-y)*sg*vr);
      return imag?U+prime*V:scalar(U+V);});
     candidates.push([...new Set(hues.filter(v=>!oldResid.has(v)))].sort((a,b)=>a-b));
    }circle.set(ck,candidates);
   }return;
  }
  const d=u.a*v.b-v.a*u.b,A=u.C.map((x,i)=>x*v.b-v.C[i]*u.b),B=v.C.map((x,i)=>x*u.a-u.C[i]*v.a);
  if(L.some(l=>l.C.some((x,t)=>l.a*A[t]+l.b*B[t]!==d*x)))return;
  const i=group[0];
  function distance(x,y,t){
   const a=at(A,t),b=at(B,t),value=rr(t)*a*a-2*zz(t)*a*b+b*b+
    W(t)*(d*d*at(norm(x,y),t)-2*d*(x*a+y*b));
   if(!Number.isSafeInteger(value))throw Error('integer overflow');return value;
  }
  if(i>=0&&samples.some(t=>distance(...P[i],t)!==d*d*W(t)*at(old[labels[i]],t)))return;
  if([0,1].some(y=>[0,1,2].every(t=>at(B,t)-zz(t)*at(A,t)===y*d*W(t))))return;
  linearPossible++;const lk=[...A,...B].map(v=>frac(v,d)).join();
  if(!G.has(lk)){const D=inv(d*d*w);
   const vals=P.map(([x,y])=>scalar(distance(x,y,s))*D%prime);
   G.set(lk,[...new Set(vals.filter(v=>!oldResid.has(v)))].sort((a,b)=>a-b));
  }
 }
 function dfs(w,k){if(w.length===6){decide(w);return;}for(let i=0;i<Math.min(8,7+k);i++)dfs([...w,i],Math.max(k,i-5));}
 dfs([],0);const masks=[...G.values(),...[...circle.values()].flat()].filter(k=>k.length<=2),U=unions([...new Map(masks.map(k=>[k.join(),k])).values()],2);
 const cap=Math.max(...U.map(s=>masks.filter(k=>k.every(v=>s.includes(v))).length));
 return {id,chart:charts[id],words,linearPossible,rationalSites:G.size,circleGenerators:circle.size,residue:prime,parameter:special,cap};
}
module.exports={charts,grade};if(require.main===module)for(let i=0;i<8;i++)console.log(JSON.stringify(grade(i)));
