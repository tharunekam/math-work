'use strict';
const {modelZeroPencil}=require('../high-model-zero/pencil.js');
const {onlyNondegenerate}=require('../six-higher-model-three-step-projection.js');
const {primitiveMat}=require('../six-higher-model-nine-projection.js');
const {pg,pd,pm,pl,modp}=require('../six-higher-eight-pin-curve-sieve.js');
const {modularFactors}=require('../five-circular-seven-ap-supports.js');
function fourSeedPencil(model,index,swap=false,merge=null){
 if(![1,3].includes(model.h)||model.d!==1||model.H.length!==4)throw Error('four-chord moving family required');
 const K=model.h===1?modelZeroPencil():require("./eisenstein-pencil.js").eisensteinPencil(swap),m=model.h===1?((a,b)=>swap?K.m(b,a):K.m(a,b)):K.m,{add,sub,mul,one,rect}=K,cross=(a,b,c,d)=>sub(mul(a,d),mul(b,c));
 const pins=model.P.map(([a,j])=>[m(a,0,j),m(-a,0,-j)]),old=[],axes=[],D0=(p,q)=>mul(sub(p[0],q[0]),sub(p[1],q[1]));
 for(let i=0;i<5;i++)for(let j=0;j<i;j++){const h=D0(pins[i],pins[j]);if(!old.some(q=>!sub(q.h,h).size))old.push({h,x:mul(pins[i][0],pins[j][1]),y:mul(pins[i][1],pins[j][0])});const t=mul(pins[i][0],pins[j][0]);if(!axes.some(s=>!sub(t,s).size))axes.push(t);}
 const i=Math.floor(index/4),j=index%4,v=m(0,1),iv=m(0,-1);
 const S=index<20?[add(pins[i][0],mul(v,mul(pins[i][0],sub(old[j].x,one)))),add(pins[i][1],mul(iv,mul(pins[i][1],sub(old[j].y,one))))]:[mul(axes[index-20],v),v];
 const L=old.map(q=>q.h);for(const p of pins){const z=D0(S,p);if(!L.some(h=>!sub(h,z).size))L.push(z);}
 let forced=null;
 if(merge!==null){
  const [a,b]=merge;
  if(index>=20||L.length!==8||!Number.isInteger(a)||!Number.isInteger(b)||a<0||a>=b||b<4||b>=8)throw Error('invalid calibrated merge');
  forced=sub(L[b],L[a]);
  L.splice(b,1);
 }
 const n=L.length;if(n!==7&&n!==8)throw Error('bad palette');
 const chartGuards=[sub(mul(S[0],S[1]),one),...L];for(let j=0;j<n;j++)for(let i=0;i<j;i++)chartGuards.push(sub(L[j],L[i]));
 const points=pins.concat([S]),records=[],frames=new Map();
 for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)for(let k=j+1;k<5;k++){
  if(n===8&&(i!==0||j!==1||k!==2))continue;
  const [u,v,w,t]=[sub(pins[j][1],pins[i][1]),sub(pins[j][0],pins[i][0]),sub(pins[k][1],pins[i][1]),sub(pins[k][0],pins[i][0])],den=cross(u,v,w,t),dd=mul(den,den);
  frames.set([i,j,k].join(),{u,v,w,t,den,dd});
  for(let a=0;a<n;a++)for(let b=0;b<n;b++)for(let c=0;c<n;c++)records.push([i,j,k,a,b,c]);
 }
 function build(id){const [i,j,k,a,b,c]=records[id],{u,v,w,t,den,dd}=frames.get([i,j,k].join()),e=sub(L[a],L[b]),f=sub(L[a],L[c]),X=cross(e,v,f,t),Y=cross(u,e,w,f),sp=r=>mul(sub(X,mul(den,r[0])),sub(Y,mul(den,r[1]))),tests=points.map(sp),labels=L.map(h=>mul(dd,h));
  const unused=points.map((_,i)=>i).filter(v=>v!==i&&v!==j&&v!==k),conditions=unused.map(v=>labels.map(h=>sub(tests[v],h)));
  const guards=[...chartGuards,X,den,sub(mul(X,Y),dd),tests[5]],groups=[];
  if(n===8)groups.push(...conditions);else{
   for(let u=0;u<3;u++){if(unused[u]<k)guards.push(...conditions[u]);for(let v=0;v<u;v++)groups.push([...conditions[u],...conditions[v],sub(tests[unused[u]],tests[unused[v]])]);}
  }
  return {norm:sub(tests[i],labels[a]),guards,groups,coord:[X,Y,den]};
 }
 return {K,points,L,n,records,build,forced};
}
function fourSeedRows(B,first,count,at=37){
 const P=65521n,x=BigInt(at),trim=p=>{while(p.length&&!p.at(-1))p.pop();return p;};
 function residue(m){if(B.K.residue)return B.K.residue(m,at);return trim(m.map(q=>{let a=0n;for(let j=q.length-1;j>=0;j--)a=(a*x+q[j])%P;return modp(Number(a));}));}
 const result=[];
 for(let id=first;id<Math.min(B.records.length,first+count);id++){
  const z=B.build(id);if(z.guards.some(q=>!q.size))continue;const groups=z.groups.filter(a=>a.every(x=>x.size)),seeds=z.norm.size?[z.norm]:groups[0];
  if(!seeds){result.push({id,wild:true});continue;}
  const G=groups.map(g=>g.map(t=>residue(B.K.rect(t)))),r=new Set();let wild=false;
  function meet(p){for(const opts of G){if(p.length<=1)break;let g=[1];for(const z of opts){g=pl(g,pg(p,z));if(g.length===p.length)break;}p=g;}return p;}
  for(const seed of seeds){let h=B.K.rect(seed);if(h.length<=1)continue;let m=residue(h);if(m.length===h.length&&meet(m).length<=1)continue;
   h=B.K.strip?B.K.strip(h,z.guards.map(B.K.rect),at):onlyNondegenerate(h,z.guards.map(B.K.rect));if(h.length<=1)continue;h=B.K.primitive?B.K.primitive(h):primitiveMat(h).rows;if(h.length<=1)continue;m=residue(h);
   if(m.length!==h.length){wild=true;break;}
   const g=meet(m);if(g.length<=1)continue;for(const f of modularFactors(g.map(BigInt)))r.add(f);
  }
  if(wild)result.push({id,wild:true});else if(r.size)result.push({id,factors:[...r]});
 }
 return {first,count,at,words:B.records.length,result};
}
module.exports={fourSeedPencil,fourSeedRows};
