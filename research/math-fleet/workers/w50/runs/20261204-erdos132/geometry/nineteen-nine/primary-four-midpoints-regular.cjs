'use strict';
// The split coordinates of a pin at angle 2 pi j/n are (zeta^j,zeta^-j).
// Each affine candidate has exact cyclotomic coordinates, with rational common denominator.
const {circleField}=require('../verify_eight_seven_chords.js');
const {finiteHosts}=require('./primary-four-midpoints-seven-chords.cjs');
function igcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
function regular(n,core,expectedColors=7){
 const R=circleField(n),mul=R.multiply,scale=R.scale,one=R.one,add=(a,b)=>a.map((v,i)=>v+b[i]),sub=(a,b)=>a.map((v,i)=>v-b[i]);
 const pins=core.flatMap(j=>[j,j+n/2]).map(j=>({x:R.root(j),y:R.root(-j),d:1n})), p=n===14?113:97,g=n===14?4:70;
 const md=v=>(v%p+p)%p, pow=(a,j)=>{let k=1;for(;j;j>>=1,a=md(a*a))if(j&1)k=md(k*a);return k;};
 if(pow(g,n)!==1||[...Array(n-1)].some((_,i)=>pow(g,i+1)===1))throw Error('primitive split root required');
 const residue=a=>a.reduce((s,x,i)=>md(s+Number(x%BigInt(p))*pow(g,i)),0);
 const phi=pins.map(v=>[residue(v.x),residue(v.y)]),kd=(x,y)=>md((x[0]-y[0])*(x[1]-y[1]));
 const key=(a,d)=>{const h=a.reduce(igcd,d);return a.map(x=>x/h).join(',')+'/'+(d/h);};
 function distance(a,b){const x=sub(scale(a.x,b.d),scale(b.x,a.d)),y=sub(scale(a.y,b.d),scale(b.y,a.d)),e=a.d*b.d;return {a:mul(x,y),d:e*e};}
 const ks=(a,b)=>{const v=distance(a,b);return key(v.a,v.d);};
 const oldMap=new Map();for(let i=0;i<8;i++)for(let j=0;j<i;j++){const v=distance(pins[i],pins[j]);oldMap.set(key(v.a,v.d),v.a);}
 const old=[...oldMap.values()],oldKeys=new Set(oldMap.keys()),labels=old.map(residue),ranks=new Set(labels);
 if(old.length!==expectedColors||ranks.size!==expectedColors||ranks.has(0))throw Error('wrong internal squared palette');
 function conjugate(a,k){return a.reduce((v,x,j)=>add(v,scale(R.root(j*k),x)),R.zero);}
 function reciprocal(a){let b=one;for(let k=2;k<n;k++)if(igcd(BigInt(k),BigInt(n))===1n)b=mul(b,conjugate(a,k));let q=mul(a,b);
  if(!q[0]||q.slice(1).some(Boolean))throw Error('nonzero rational norm required');
  return q[0]<0n?[scale(b,-1n),-q[0]]:[b,q[0]];
 }
 const sites=new Map();function remember(x,y,d){
   const h=x.concat(y).reduce(igcd,d);x=x.map(v=>v/h);y=y.map(v=>v/h);d/=h;
   const tag=x.join(',')+'|'+y.join(',')+'|'+d;if(sites.has(tag))return;
   const a={x,y,d},spokes=pins.map(v=>ks(v,a));
   if(spokes.includes(key(R.zero,1n))||new Set([...oldKeys,...spokes]).size>9)return;
   sites.set(tag,{...a,circle:mul(x,y).every((v,j)=>v===one[j]*d*d),spokes});
 }
 remember(R.zero,R.zero,1n); // the center may have eight equal fresh spokes
 let seeds=0,modSurvivors=0;
 for(let a=0;a<8;a++)for(let b=a+1;b<8;b++)for(let c=b+1;c<8;c++){
  const T=sub(pins[b].y,pins[a].y),U=sub(pins[b].x,pins[a].x),V=sub(pins[c].y,pins[a].y),W=sub(pins[c].x,pins[a].x);
  const D=sub(mul(T,W),mul(U,V)),[adj,d]=reciprocal(D),dt=residue(D);
  if(!dt)throw Error('singular reduced frame');const dinv=pow(dt,p-2);
  const [t,u,v,w]=[T,U,V,W].map(residue);
  for(let l=0;l<old.length;l++)for(let m=0;m<old.length;m++)for(let h=0;h<old.length;h++){
   seeds++;const e=labels[l]-labels[m],f=labels[l]-labels[h],rx=md((e*w-u*f)*dinv),ry=md((t*f-v*e)*dinv),rz=[rx,ry];
   if(kd(rz,phi[a])!==labels[l]||new Set([...ranks,...phi.map(v=>kd(rz,v))]).size>9)continue;modSurvivors++;
   const E=sub(old[l],old[m]),F=sub(old[l],old[h]),x=mul(adj,sub(mul(E,W),mul(U,F))),y=mul(adj,sub(mul(T,F),mul(V,E)));
   const z={x,y,d};if(ks(z,pins[a])!==key(old[l],1n))continue;remember(x,y,d);
  }
 }
 const extra=[...sites.values()],dist=extra.map((a,i)=>extra.map((b,j)=>i<j?ks(a,b):null)),oldK=new Set(oldKeys);
 let maximum=8,visits=0;function extend(picked,from,used,circles){maximum=Math.max(maximum,8+picked.length);visits++;
  for(let j=from;j<extra.length;j++){const a=extra[j];if(circles&&a.circle)continue;
   const u=new Set([...used,...a.spokes,...picked.map(h=>dist[h][j])]);if(u.size<=9)extend([...picked,j],j+1,u,circles||a.circle);
  }}
 extend([],0,oldK,false);
 return {n,axes:core,p,seeds,modSurvivors,extra:extra.length,circular:extra.filter(a=>a.circle).length,noncentralOffCircle:extra.filter(a=>!a.circle&&(a.x.some(Boolean)||a.y.some(Boolean))).length,maximum,visits};
}
function run(){return [7,8].flatMap(n=>finiteHosts(n).map(c=>regular(2*n,c.ex)));}
if(require.main===module)process.stdout.write(JSON.stringify(run(),null,2)+'\n');
module.exports={regular,run};
