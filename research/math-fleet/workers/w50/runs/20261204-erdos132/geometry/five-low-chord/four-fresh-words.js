'use strict';
function fourFreshWords(K,P,M,chart,noncentralWord) {
 const {C,O,I,k,add,sub,mul,zero}=K,{trim,plus,minus,scale,times,normalize,gcd,quot}=P,{Q,L}=chart,det=(a,b)=>sub(mul(a[0],b[1]),mul(a[1],b[0]));
 const frames=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)for(let l=j+1;l<5;l++){const p=K.pins[i],e=K.pins[j].map((v,h)=>sub(v,p[h])),f=K.pins[l].map((v,h)=>sub(v,p[h]));frames.push({i,j,l,e,f,H:mul(C(2),mul(k,det(e,f)))});}
 const common=frames.reduce((v,q)=>mul(v,q.H),I),den=scale(Q[0],common),den2=times(den,den),palette=L.map(v=>scale(times(v,Q[0]),mul(common,common))),pins=K.pins.map(p=>p.map(v=>scale(den,v)));
 function norm(x,y){return plus(times(x,x),scale(times(y,y),k));}
 const db=new Map(),pool=[],cache=new Map(),stats={words:0,noncentral:0,constant:0,finite:0,free:0,collision:0};
 function support(v){if(!v.length)return [];const key=v.map(a=>a.join(',')).join('/');if(!cache.has(key))cache.set(key,normalize(v));return cache.get(key);}
 for(const fr of frames){const h=frames.filter(v=>v!==fr).reduce((s,q)=>mul(s,q.H),I);
  for(let a=0;a<7;a++)for(let b=0;b<7;b++)for(let c=0;c<7;c++){
   const u=minus(L[a],L[b]),v=minus(L[a],L[c]),x=scale(minus(scale(u,fr.f[1]),scale(v,fr.e[1])),mul(k,h)),y=scale(minus(scale(v,fr.e[0]),scale(u,fr.f[0])),h);
   const D=pins.map(p=>norm(minus(x,p[0]),minus(y,p[1]))),rad=support(minus(D[fr.i],palette[a]));
   db.set([fr.i,fr.j,fr.l,a,b,c].join(','),{x,y,D,rad});
  }
 }
 for(let w=0;w<32768;w++){
  const labels=[w>>12,(w>>9)&7,(w>>6)&7,(w>>3)&7,w&7],known=[],unknown=[];
  for(let i=0;i<5;i++)(labels[i]===7?unknown:known).push(i);if(known.length<3)continue;stats.words++;
  if(!noncentralWord(M,w))continue;stats.noncentral++;
  const [i,j,l]=known,t=db.get([i,j,l,labels[i],labels[j],labels[l]].join(','));let f=t.rad;
  function restrict(eq){if(!f.length)f=support(eq);else if(eq.length)f=gcd(f,support(eq));}
  for(const a of known.slice(3)){if(f.length===1)break;restrict(minus(t.D[a],palette[labels[a]]));}
  if(f.length!==1&&unknown.length===2)restrict(minus(t.D[unknown[0]],t.D[unknown[1]]));
  if(f.length===1){stats.constant++;continue;}
  if(f.length){f=quot(f,gcd(f,P.derivative(f)));const forbidden=chart.ban.slice();
   if(unknown.length){const h=t.D[unknown[0]];forbidden.push(h,...palette.map(v=>minus(v,h)));}
   let bad=false;for(const b of forbidden){if(!b.length){bad=true;break;}const g=gcd(f,b);if(g.length>1)f=quot(f,g);if(f.length<=1){bad=true;break;}}if(bad){stats.collision++;continue;}
   stats.finite++;
  }else stats.free++;
  pool.push({w,f,x:t.x,y:t.y});
 }
 return {pool,pins,den,den2,palette,stats};
}
module.exports={fourFreshWords};
