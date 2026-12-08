'use strict';
function fourFreshGlobal(edge,known,zero,mandatory=6) {
 const fixed=Array.from({length:mandatory},(_,i)=>i),extra=new Set([-1]),seen=new Set(),sizes={},second={},minRare={},bad=[];
 const baseCounts=new Map();for(let i=0;i<mandatory;i++)for(const h of edge[i]){if(h===zero||!known.has(h))throw Error('inconsistent fixed seed labels');baseCounts.set(h,(baseCounts.get(h)||0)+1);}
 for(const row of edge)for(const h of row)if(known.size<8&&h!==zero&&!known.has(h))extra.add(h);
 let maximum=mandatory;
 for(const h of extra){const ok=t=>t!==zero&&(known.has(t)||t===h),v=[];
  for(let i=mandatory;i<edge.length;i++)if(fixed.every(j=>ok(edge[i][j])))v.push(i);
  function visit(S,V) {
   maximum=Math.max(maximum,S.length);
   if(S.length>=17){const key=S.join(',');
    if(!seen.has(key)){seen.add(key);const counts=new Map();for(let i=1;i<S.length;i++)for(let j=0;j<i;j++){const a=edge[S[i]][S[j]];counts.set(a,(counts.get(a)||0)+1);}
     const n=S.length,q=[...counts.values()].sort((a,b)=>a-b);sizes[n]=(sizes[n]||0)+1;second[n]=Math.max(second[n]||0,q[1]);minRare[n]=Math.min(minRare[n]??8,q.filter(v=>v<=n).length);if(q[1]>n)bad.push({sites:S.slice(),multiplicities:q});}}
   for(let i=0;i<V.length;i++){if(S.length+V.length-i<Math.min(17,maximum+1))break;
    visit([...S,V[i]],V.slice(i+1).filter(j=>ok(edge[j][V[i]])));}
  }visit(fixed,v);
 }
 return {maximum,sizes,second,minRare,bad};
}
function fixedFourFresh(data,grade,a,b) {
 const {K,chart}=data;
 const {O,C,I,add,sub,mul,zero,k}=K,ab=mul(a,b),a2=mul(a,a),b2=mul(b,b);
 const top=f=>add(add(mul(f[0]||O,b2),mul(f[1]||O,ab)),mul(f[2]||O,a2));
 if(chart.ban.some(f=>zero(top(f))))return {lower:true};
 const d=top(chart.Q[0]),[x,y]=chart.Q.slice(1,3).map(top),L=chart.L.map(top),pins=K.pins;
 const dt=(x,y)=>add(mul(x,x),mul(k,mul(y,y))),tr=[];
 const minus=(a,b)=>a.map((v,i)=>sub(v,b[i])),dist=(p,q)=>dt(...minus(p,q));
 for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)for(let l=j+1;l<5;l++){const e=minus(pins[j],pins[i]),f=minus(pins[l],pins[i]),h=mul(C(2),mul(k,sub(mul(e[0],f[1]),mul(e[1],f[0]))));tr.push({i,j,l,e,f,h});}
 const H=tr.reduce((v,a)=>mul(v,a.h),I),den=mul(H,d),pal=L.map(v=>mul(mul(H,den),v)),tag=a=>a.join(','),vals=new Map(),id=a=>{const k=tag(a);if(!vals.has(k))vals.set(k,vals.size);return vals.get(k);};
 const known=new Set(pal.map(id)),anchors=[...pins.map(p=>p.map(v=>mul(v,den))),[mul(H,x),mul(H,y)]],all=anchors.slice(),seen=new Set(all.map(q=>q.map(tag).join('/'))),z=id(O);
 function take(q){const key=q.map(tag).join('/');if(seen.has(key))return;
  const a=new Set(known);for(const p of anchors){const j=id(dist(q,p));if(j===z)return;a.add(j);if(a.size>8)return;}seen.add(key);all.push(q);}
 take([O,O]);
 for(const fr of tr){const h=tr.filter(t=>t!==fr).reduce((v,t)=>mul(v,t.h),I);for(const a of L)for(const b of L)for(const c of L){
  const v=sub(a,b),w=sub(a,c),q=[mul(mul(k,h),sub(mul(fr.f[1],v),mul(fr.e[1],w))),mul(h,sub(mul(fr.e[0],w),mul(fr.f[0],v)))];
  if(zero(sub(dist(q,anchors[fr.i]),mul(mul(H,den),a))))take(q);
 }}
 const edge=all.map((a,i)=>all.slice(0,i).map(b=>id(dist(a,b))));return {sites:all.length,...grade(edge,known,z)};
}
function infinityFourFresh(data,grade){if(data.chart.axis)return {absent:true};return fixedFourFresh(data,grade,data.K.I,data.K.O);}
module.exports={fourFreshGlobal,fixedFourFresh,infinityFourFresh};
