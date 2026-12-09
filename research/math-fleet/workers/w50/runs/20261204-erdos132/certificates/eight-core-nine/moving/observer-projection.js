'use strict';
const P=require('./polynomial.js');
const {trim,add,sub,mul,scale,square,primitive,gcd,quotient,radical,key,S,one,gcdInt}=P;
function exactRoot(f){
 if(!f.length)return [];if(f.at(-1)<0n||f.length%2===0)return null;
 const d=(f.length-1)/2,a=Array(d+1).fill(0n);
 let n=f.at(-1),x=n,y=(n+1n)/2n;while(y<x){x=y;y=(x+n/x)/2n;}
 if(x*x!==n)return null;a[d]=x;
 for(let i=d-1;i>=0;i--){const b=(f[d+i]||0n)-(square(a)[d+i]||0n);
  if(b%(2n*x)!==0n)return null;a[i]=b/(2n*x);}
 return square(a).join(',')===f.join(',')?a:null;
}
function model556(){
 const n=[-1n],N=scale(S,-1);
 const pins=[[n,[]],[one,[]],[[],n],[[],one],[S,N],[S,S],[N,N],[N,S]];
 const u=add(scale(square(S),2),one),old=[[4n],[2n],add(u,scale(S,2)),sub(u,scale(S,2)),scale(square(S),4),scale(square(S),8)];
 return {pins,old,form:[1n,0n,1n],symmetry:8};
}
function observerProjection(model,cap=9){
 const {pins,old}=model,[A,B,C]=model.form,T=4n*A*C-B*B,n=pins.length,budget=cap-old.length;
 const q=(x,y)=>add(add(scale(square(x),A),scale(mul(x,y),B)),scale(square(y),C));
 const dot2=(x,y,u,v)=>add(add(scale(mul(x,u),2n*A),scale(mul(y,v),2n*C)),scale(add(mul(x,v),mul(y,u)),B));
 const str=p=>p.map(v=>v.join(',')).join('/'),eq=(a,b)=>a.join(',')===b.join(',');
 const generic=new Map(),supports=new Map(),seen=new Set();
 const cuts=new Map();
 for(let i=0;i<old.length;i++){cuts.set(key(old[i]),old[i]);for(let j=0;j<i;j++)cuts.set(key(sub(old[i],old[j])),sub(old[i],old[j]));}
 let bad=one;for(const a of cuts.values())if(a.length>1)bad=mul(bad,a);bad=radical(bad);
 const clean=f=>quotient(f,gcd(f,bad));
 function support(f){if(f.length<2)return;f=clean(radical(f));if(f.length>1)supports.set(key(f),f.map(String));}
 function single(x,y,dx,dy,D,H){
  // Numerators are x+dx*sqrt(H), y+dy*sqrt(H), over D.
  const root=exactRoot(H);
  if(root && (dx.length||dy.length)){
   for(const sign of (root.length?[1,-1]:[1]))single(add(x,scale(mul(dx,root),sign)),add(y,scale(mul(dy,root),sign)),[],[],D,[]);return;
  }
  if(pins.some(([a,b])=>!dx.length&&!dy.length&&eq(x,mul(a,D))&&eq(y,mul(b,D))))return;
  const token=str([x,y,dx,dy,D,H]);if(seen.has(token))return;seen.add(token);
  const offset=mul(H,q(dx,dy)),den=square(D);
  const words=pins.map(([a,b])=>{const u=sub(x,mul(a,D)),v=sub(y,mul(b,D));return [add(q(u,v),offset),dot2(u,v,dx,dy)];});
  const labels=old.map(r=>[mul(den,r),[]]);
  const novelty=[], assigned=words.map(p=>{let idx=labels.findIndex(a=>str(a)===str(p));if(idx!==-1)return idx;
    idx=novelty.findIndex(a=>str(a)===str(p));if(idx===-1){idx=novelty.length;novelty.push(p);}return labels.length+idx;});
  if(novelty.length<=budget){generic.set(token,{point:[x,y,dx,dy,D,H].map(v=>v.map(String)),spokeLabels:assigned});return;}
  const forms=[...labels,...novelty],memo=new Map();
  function condition(i,j){const k=i+','+j;if(memo.has(k))return memo.get(k);
   const a=sub(forms[i][0],forms[j][0]),b=sub(forms[i][1],forms[j][1]);let f;
   if(!b.length)f=primitive(a);else if(!a.length)f=primitive(mul(H,b));
   else f=primitive(sub(square(a),mul(H,square(b))));
   if(!f.length)throw Error('unsplit radical square');memo.set(k,f);return f;
  }
  function grade(f){const representatives=labels.map((_,i)=>i);
   for(let w=0;w<novelty.length;w++){const i=labels.length+w;let hit=false;
    for(const j of representatives){const g=gcd(f,condition(i,j));
      if(g.length===f.length){hit=true;break;}
      if(g.length>1){grade(g);grade(quotient(f,g));return;}}
    if(!hit){representatives.push(i);if(representatives.length>cap)return;}
   }
   support(f);
  }
  const tried=new Set();
  for(let w=0;w<=budget;w++){
   const i=labels.length+w;
   for(let j=0;j<i;j++){let f=condition(i,j);if(f.length<=1)continue;
    f=clean(radical(f));f=quotient(f,gcd(f,D));const k=key(f);
    if(f.length>1&&!tried.has(k)){tried.add(k);grade(f);}
   }
  }
 }
 const pos=p=>pins.findIndex(q=>str(q)===str(p));
 const group=[];
 if(model.perms)group.push(...model.perms);
 else if(model.symmetry===8){
  for(const swap of [false,true])for(const sx of [1,-1])for(const sy of [1,-1]){
   group.push(pins.map(p=>pos([scale(p[swap?1:0],sx),scale(p[swap?0:1],sy)])));}
 }else group.push(pins.map((_,i)=>i));
 if(group.some(p=>new Set(p).size!==n||p.includes(-1)))throw Error('invalid pin symmetry');
 const orbitMinimal=ids=>!group.some(g=>ids.map(i=>g[i]).sort((x,y)=>x-y).join(',')<ids.join(','));
 let pairs=0,triples=0;
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
  const [a,b]=pins[i],x=sub(pins[j][0],a),y=sub(pins[j][1],b),U=q(x,y);
  const v=add(scale(x,2n*A),scale(y,B)),w=add(scale(x,B),scale(y,2n*C));
  if(orbitMinimal([i,j]))for(const f of old)for(const g of old){
    pairs++;const h=add(sub(f,g),U),D=scale(U,2n*T),H=scale(sub(scale(mul(U,f),4),square(h)),T);
    single(add(mul(D,a),scale(mul(h,x),T)),add(mul(D,b),scale(mul(h,y),T)),scale(w,-1),v,D,H);
  }
  for(let k=j+1;k<n;k++)if(orbitMinimal([i,j,k])){
   const z=sub(pins[k][0],a),t=sub(pins[k][1],b),Q=q(z,t);
   const V=add(scale(z,2n*A),scale(t,B)),W=add(scale(z,B),scale(t,2n*C)),D=sub(mul(v,W),mul(w,V));
   if(!D.length)continue;triples++;support(D);
   single(add(mul(a,D),sub(mul(U,W),mul(w,Q))),add(mul(b,D),sub(mul(v,Q),mul(V,U))),[],[],D,[]);
  }
 }
 return {pairs,triples,probed:seen.size,forbidden:bad.map(String),generic:[...generic.values()],supports:[...supports.values()]};
}
module.exports={model556,observerProjection,exactRoot};
if(require.main===module)console.log(JSON.stringify(observerProjection(model556())));
