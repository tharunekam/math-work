'use strict';
function fourFreshBank(data,K,P,which) {
 const {r,chart}=data,{plus,minus,scale,times}=P,{C,O,k}=K;
 const common=r.den.length&&r.den[0]; // seed and center are inserted in exactly the same frame as pin reconstructions
 let frame=K.I;
 for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)for(let l=j+1;l<5;l++){
  const e=K.pins[j].map((x,n)=>K.sub(x,K.pins[i][n])),f=K.pins[l].map((x,n)=>K.sub(x,K.pins[i][n]));
  frame=K.mul(frame,K.mul(C(2),K.mul(k,K.sub(K.mul(e[0],f[1]),K.mul(e[1],f[0])))));
 }
 const anchors=[...r.pins,[scale(chart.Q[1],frame),scale(chart.Q[2],frame)]],all=anchors.slice(),seen=new Set(),tag=p=>p.map(s=>s.map(z=>z.join(',')).join('/')).join(':');
 for(const a of anchors){const h=tag(a);if(seen.has(h))throw Error('duplicated mandatory seed');seen.add(h);}
 for(const p of [[[],[]],...r.pool.filter(which).map(v=>[v.x,v.y])]){const h=tag(p);if(!seen.has(h)){seen.add(h);all.push(p);}}
 const edge=all.map((v,i)=>all.slice(0,i).map(q=>{const x=minus(v[0],q[0]),y=minus(v[1],q[1]);return plus(times(x,x),scale(times(y,y),k));}));
 return {all,edge,known:r.palette};
}
function fourFreshCritical(B,P) {
 const key=p=>p.map(s=>s.join(',')).join('/'),colors=[],ids=new Map(),id=p=>{const k=key(p);if(!ids.has(k)){ids.set(k,colors.length);colors.push(p);}return ids.get(k);};
 const known=new Set(B.known.map(id)),edge=B.edge.map(row=>row.map(id)),classes=new Map(),plain=[],rootPairs=new Set(),base=[0,1,2,3,4,5];
 function compare(a,b){if(a!==b)rootPairs.add(Math.min(a,b)*colors.length+Math.max(a,b));}
 const toKnown=a=>{for(const h of known)compare(a,h);};
 const blockers=[];
 for(let j=6;j<edge.length;j++){
  const h=[...new Set(base.map(i=>edge[j][i]).filter(h=>!known.has(h)))];
  if(h.length>=2){toKnown(h[0]);toKnown(h[1]);compare(h[0],h[1]);blockers.push(j);continue;}
  if(!h.length)plain.push(j);else {if(!classes.has(h[0]))classes.set(h[0],[]);classes.get(h[0]).push(j);}
 }
 for(const a of classes.keys()){toKnown(a);for(const b of classes.keys())if(a<b)compare(a,b);}
 const mutual=(i,j)=>edge[Math.max(i,j)][Math.min(i,j)];
 if(plain.length+6>=17){
  const h=new Set();for(let i=0;i<plain.length;i++)for(let j=0;j<i;j++)h.add(mutual(plain[i],plain[j]));
  for(const a of h)if(!known.has(a)){toKnown(a);for(const b of h)if(a<b&&!known.has(b))compare(a,b);}
 }
 for(const [h,sites] of classes){const v=plain.concat(sites);if(v.length+6<17)continue;
  for(let i=0;i<v.length;i++)for(let j=0;j<i;j++){const a=mutual(v[i],v[j]);if(!known.has(a)&&a!==h){toKnown(a);compare(a,h);}}
 }
 return {colors,known,edge,plain,classes,blockers,tests:[...rootPairs].map(s=>P.minus(colors[Math.floor(s/colors.length)],colors[s%colors.length]))};
}
function fourFreshMax(edge,known,stop=Infinity) {
 const n=edge.length,base=[0,1,2,3,4,5],hues=new Set([-1]);for(let i=1;i<n;i++)for(const h of edge[i])if(!known.has(h))hues.add(h);
 let maximum=6;
 for(const h of hues){const ok=z=>known.has(z)||z===h,eligible=[];
  for(let i=6;i<n;i++)if(base.every(j=>ok(edge[i][j])))eligible.push(i);
  function visit(k,v){if(k>maximum)maximum=k;if(maximum>=stop)return;for(let j=0;j<v.length&&k+v.length-j>maximum;j++)visit(k+1,v.slice(j+1).filter(i=>ok(edge[i][v[j]])));}
  visit(6,eligible);if(maximum>=stop)break;
 }return maximum;
}
module.exports={fourFreshBank,fourFreshCritical,fourFreshMax};
