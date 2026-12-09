'use strict';
const {field}=require('./cyclotomic-pin-incidence.js');
function linear(model,chart,mode,options={}){
 const h=model.torsion,K=field(h),{F,add,sub,mul,div,zero}=K,O=F(1),Z=F(0);
 const pow=[O];for(let j=1;j<h;j++)pow.push(mul(pow.at(-1),F(0,1)));
 const pin=[[Z,Z],...model.pins.map(([,k])=>[pow[k],pow[(h-k)%h]])],dist=(a,b)=>mul(sub(a[0],b[0]),sub(a[1],b[1]));
 const old=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){
  const d=dist(pin[i],pin[j]);if(!old.some(e=>zero(sub(e,d))))old.push(d);
 }
 const vplus=(a,b)=>a.map((x,i)=>add(x,b[i])),vminus=(a,b)=>a.map((x,i)=>sub(x,b[i])),scale=(k,a)=>a.map(x=>mul(k,x));
 const vector=(a,b,c)=>[a,b,c],key=a=>a.map(f=>f.toJSON()).join(';'),nullv=[Z,Z,Z];
 const [kind,aa,bb]=chart.split('-'),i=Number(aa),j=Number(bb),[u,v]=pin[i];
 let t,e,A,B;
 if(kind==='circle'){t=sub(Z,u);e=O;A=sub(old[j],mul(v,u));B=v;}
 else{let [a,b]=pin[j];t=sub(a,u);e=Z;A=sub(mul(a,b),mul(u,v));B=sub(v,b);}
 // Y=(A+BX)/(t+eX). Each squared pin spoke is a quadratic divided by t+eX.
 const J=vector(t,e,Z),H=old.map(q=>scale(q,J));
 const tags=[];
 for(const [p,q] of pin){
  const a=sub(A,mul(q,t)),b=sub(B,mul(q,e));
  const r=[sub(Z,mul(p,a)),sub(a,mul(p,b)),b];
  let n=H.findIndex(s=>key(s)===key(r));if(n<0){n=H.length;H.push(r);}tags.push(n);
 }
 if(H.length!==7)throw Error('not a seven-hue chart');
 const [x,y]=pin[1],[u2,v2]=pin[2],d=sub(mul(x,v2),mul(y,u2));
 const crows=[];
 for(let i=3;i<5;i++){let [a,b]=pin[i],l=div(sub(mul(a,v2),mul(b,u2)),d),m=div(sub(mul(x,b),mul(y,a)),d),k=sub(sub(O,l),m);
  crows.push([sub(Z,k),sub(Z,l),sub(Z,m),i===3?O:Z,i===4?O:Z,sub(Z,k)]);
 }
 const forms=crows.map(R=>{const A=R.slice(0,5).map(r=>H.concat([nullv]).map(h=>scale(r,h)));return A;});
 const spans=[],generic=[],rational=[],quad=new Map(),counts={checked:0,impossible:0,linearOrQuadratic:0,generic:0};
 const monic=g=>{const c=g.slice().reverse().find(x=>!zero(x));return c?g.map(x=>div(x,c)):null;};
 const pc=a=>{a=a.slice();while(a.length&&zero(a.at(-1)))a.pop();return a;};
 const plus=(a,b)=>pc(Array.from({length:Math.max(a.length,b.length)},(_,i)=>add(a[i]||Z,b[i]||Z)));
 const minus=(a,b)=>pc(Array.from({length:Math.max(a.length,b.length)},(_,i)=>sub(a[i]||Z,b[i]||Z)));
 const times=(a,b)=>{if(!a.length||!b.length)return [];const out=Array(a.length+b.length-1).fill(Z);
  a.forEach((v,i)=>b.forEach((u,j)=>out[i+j]=add(out[i+j],mul(v,u))));return pc(out);};
 const sc=(c,a)=>pc(a.map(t=>mul(c,t))),mon=a=>{a=pc(a);return a.length?sc(div(O,a.at(-1)),a):[];};
 const pgcd=(a,b)=>{a=pc(a);b=mon(b);while(b.length){if(b.length===1)return [O];
  while(a.length>=b.length){const i=a.length-b.length,lc=a.at(-1);b.forEach((z,j)=>a[i+j]=sub(a[i+j],mul(lc,z)));a=pc(a);}
  [a,b]=[b,mon(a)];}return mon(a);};
 const psum=(...v)=>v.reduce(plus,[]);const square=a=>times(a,a);
 const J0=pc(J),XJ=[Z,...J0],YJ=pc([A,B]),H0=H.map(pc);
 const D=sub(mul(y,u2),mul(x,v2)),iv=div(O,D);
 const xy=(f,g)=>[sc(iv,minus(sc(u2,f),sc(x,g))),sc(iv,minus(sc(y,g),sc(v2,f)))];
 const starXY=(v,unit)=>xy(plus(minus(v[0],v[1]),unit),plus(minus(v[0],v[2]),unit));
 function record(L,conditions,alternatives){
  let g=[];for(const c of conditions){if(c.length){g=pgcd(g,c);if(g.length===1){counts.impossible++;return;}}}
  const polys=new Map();for(const a of alternatives){
   const f=pgcd(g,a);
   if(!f.length){counts.generic++;generic.push(L.join(''));return true;}
   if(f.length>1)polys.set(key(f),f);
  }
  if(!polys.size){counts.impossible++;return;}counts.linearOrQuadratic++;
  for(const [k,f] of polys){if(!quad.has(k))quad.set(k,{coefficients:f,words:[]});quad.get(k).words.push(L.join(''));}
 }
 function test(L){
  if(L.every((v,i)=>v===tags[i]))return;counts.checked++;
  const E=[],G=[];for(let r=0;r<2;r++){
   const R=crows[r];let A=scale(R[5],J),B=Z;
   for(let i=0;i<5;i++){A=vplus(A,forms[r][i][L[i]]);if(L[i]===7)B=add(B,R[i]);}
   G.push(pc(A));E.push(B);
  }
  const e=E.findIndex(c=>!zero(c)),named=L.map(q=>q===7?[]:H0[q]);const conditions=[];
  if(e>=0)conditions.push(minus(sc(E[1],G[0]),sc(E[0],G[1])));else conditions.push(...G);
  if(conditions.some(q=>q.length===1)){counts.impossible++;return;}
  let g=[];for(const q of conditions)if(q.length)g=pgcd(g,q);
  if(g.length===1){counts.impossible++;return;}
  if(e>=0||!L.includes(7)){
   const f=e>=0?sc(div(sub(Z,O),E[e]),G[e]):[],D0=L.map((q,i)=>q===7?f:named[i]),[U,V]=starXY(D0,J0);
   const norm=minus(times(U,V),times(J0,D0[0])),gg=pgcd(g,norm);
   if(gg.length===1){counts.impossible++;return;}
   const spoke=times(minus(U,XJ),minus(V,YJ)),alts=H0.map(r=>minus(spoke,times(J0,r)));
   if(e>=0)alts.push(minus(spoke,times(J0,f)));else alts.push([]); // an unallocated eighth hue may be this edge
   if(e>=0&&(!f.length||H0.some(h=>!minus(h,f).length))){counts.impossible++;return;}
   if(!spoke.length){counts.impossible++;return;}
   if(record(L,[gg],alts)){
    const supplied=e>=0?times(J0,f):(H0.some(h=>!minus(spoke,times(J0,h)).length)?null:spoke);
    rational.push({word:L.join(''),u:U,v:V,supplied});
   }
   return;
  }
  const [u0,v0]=starXY(named,J0),ind=L.map(a=>a===7?[O]:[]),[u1,v1]=starXY(ind,[]);
  const q0=minus(times(u0,v0),times(J0,named[0])),q1=minus(plus(times(u1,v0),times(v1,u0)),times(J0,ind[0])),q2=times(u1,v1);
  const a=psum(times(XJ,YJ),sc(sub(Z,O),times(YJ,u0)),sc(sub(Z,O),times(XJ,v0)),times(J0,named[0]));
  const b=minus(minus(times(J0,ind[0]),times(YJ,u1)),times(XJ,v1));
  const opts=[...H0.map(s=>[minus(a,times(J0,s)),b]),[a,minus(b,J0)]];
  const alts=opts.map(([A,B])=>B.length?plus(minus(times(q2,square(A)),times(q1,times(A,B))),times(q0,square(B))):A);
  record(L,[g,...(!q1.length&&!q2.length?[q0]:[])],alts);
 }
 const L=[];
 function walk(){if(L.length===5){if(new Set(L.filter(z=>z>=3)).size===4)test(L);return;}
  for(let v=0;v<8;v++){L.push(v);if(new Set(L.filter(t=>t>=3)).size+5-L.length>=4)walk();L.pop();}
 }
 walk();
 const hues=[],hids=new Map(),index=f=>{const k=key(f);if(!hids.has(k)){hids.set(k,hues.length);hues.push(f);}return hids.get(k);};
 H0.forEach(f=>index(times(J0,f)));const reserve=rational.map(t=>t.supplied?index(t.supplied):-1);
 const ed=rational.map((t,i)=>rational.slice(0,i).map(v=>index(times(minus(t.u,v.u),minus(t.v,v.v)))));
 let best=0;
 function visit(sel,tail,f){best=Math.max(best,sel.length);for(let k=0;k<tail.length;k++){
  if(sel.length+tail.length-k<=best)return;
  const j=tail[k],vals=new Set([f,reserve[j],...sel.map(i=>ed[j][i])].filter(z=>z>=7));
  if(vals.size<=1)visit([...sel,j],tail.slice(k+1),vals.size?[...vals][0]:-1);
 }}
 visit([],rational.map((_,i)=>i),-1);
 const undetermined=generic.length-rational.length,highRequired=16-(options.shallowBound??[14,11,14,12,14,13,13,13,13,13][mode]);
 const cut=best+undetermined<highRequired,walls=new Map();
 if(cut&&generic.length>=highRequired)for(let j=0;j<hues.length;j++)for(let i=0;i<j;i++){
  const d=mon(minus(hues[i],hues[j]));if(d.length>1)walls.set(key(d),d);
 }
 const constantWalls=new Map();
 if(options.paletteConstants)for(const f of options.paletteConstants)for(const g of H0.slice(3)){
  let form=[];if(f.length===2)form=plus(sc(f[0],J0),sc(f[1],g));
  else form=psum(sc(f[0],square(J0)),sc(f[1],times(J0,g)),sc(f[2],square(g)));
  if(!form.length)throw Error('a purportedly fresh spoke is constant on the chart');
  const z=mon(form);if(z.length>1)constantWalls.set(key(z),z);
 }
 return {model:mode,chart,seedWord:tags,counts,generic,genericRational:rational.map(x=>x.word),
  highRequired,genericCompatible:best,undetermined,isolatedByHighStars:cut,
  distinctLinearCarriers:quad.size,quadratics:[...quad.values()],genericWalls:[...walls.values()],...(options.paletteConstants?{constantWalls:[...constantWalls.values()]}:{})};
}
module.exports={linear};
