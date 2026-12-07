"use strict";
function runShell(L, packet, cuts, refs, axes, rules, runtime, bound, options={}){
 const n=51,F=2601n,W=1000000000n,scale=1n<<70n, floor=(x,y)=>x<0n?-((-x+y-1n)/y):x/y;
 const E=runtime(packet),d=E.get('energy-costs-capacity').pricesForVariance(n,L),j=E.get('energy-costs-joint').pricesForVariance(n,L);
 const h=E.get('lattice-small-high').lowerPanel(n,...cuts.local.spec,E.data['inputs-58-60.json'].records[0],{onlyIngredients:true}).f;
 const num=x=>{let t=Number(x);if(!Number.isSafeInteger(t)||BigInt(t)!==x)throw Error('unsafe coefficient');return t;};
 const P=BigInt(refs.natural.naturalPermanent),mass=[0n,...refs.natural.occupancyNumerators.map(BigInt)],ref=refs.rows.map(x=>({...x,sl:x.sl.map(BigInt),lg:x.lg.map(BigInt)}));
 // Turn each potentially failing local/medium box into integer feature half-spaces.
 const raw=Array.from({length:n},(_,i)=>Array.from({length:n},(_,v)=>{
   const a=BigInt(v-i),sq=a*a;if(i===0||v===0||(v-i)**2+Math.abs(v-i)>L)return null;
   const nat=floor(W*mass[i]*refs.log(BigInt(v),BigInt(i))[0],P*scale);
   return [d.w3[i]*sq,-d.w2[i]*sq,-2n*h[i]*a,-2n*d.a[i]*a,-2n*j.a[i]*a,-2n*h[i]*a,-floor(nat*F,1000n),...ref.map(q=>-floor(floor(W*q.sl[i]*(q.lg[v]-q.lg[i]),scale*scale)*F,1000n))].map(num);
 }));
 const planes=[0,...ref.map(r=>r.base)],target=planes.map(b=>-num(floor((BigInt(L)*W/(256n*F)-BigInt(b))*F,1000n)));
 const tests=cuts.cuts.filter(x=>!x[6]).map(([lo,hi,b,g,c,j])=>[L*lo,-L*hi,-L*b,-L*c,-L*j,-L*g,...target]);
 if(!tests.length)return {L,seen:0,visited:0,failed:0,direct:true};
 if(tests.length>30)throw Error('test mask width');
 const K=6+planes.length,map=new Map;
 for(const a of [...Array.from({length:K},(_,i)=>Array.from({length:K},(_,j)=>Number(i===j))),...axes]){
  const v=Array.from({length:K},(_,i)=>a[i]||0);if(v.some(c=>!Number.isSafeInteger(c)||c<0))throw Error('invalid direction');
  map.set(v.join(','),v.map((c,i)=>[i,c]).filter(q=>q[1]));
 }
 const dirs=[...map.values()],D=dirs.length,weights=dirs.map(v=>v.reduce((s,[i,c])=>s+((i>=2&&i<=4)?c:0),0)),inf=-Infinity;
 const safe=x=>{if(!Number.isSafeInteger(x))throw Error('integer bound exceeded');return x;};
 const linear=(a,v)=>num(v.reduce((s,[i,w])=>s+BigInt(w)*BigInt(a[i]),0n));
 const thresholds=dirs.map(v=>tests.map(t=>linear(t,v)));
 const costs=raw.map(row=>row.map(a=>a?Float64Array.from(dirs,v=>linear(a,v)):null));
 // Generate the exact band-permutation graph. A vertex records the occupied sliding
 // window and the squared displacement already spent.
 const eg=E.get('edge-gram52').context(n,L,refs.gram),layers=[];
 E.get('exact-energy-path').visit(n,L,(i,keys,next,edges)=>{
   const egpen=eg.layer(i,keys,next,edges),offset=new Int32Array(keys.length+1);for(let e=0;e<edges.length;e+=3)offset[edges[e]+1]++;
   for(let h=1;h<offset.length;h++)offset[h]+=offset[h-1];
   layers[i]={nkeys:keys.length,size:next.length,edges:Int32Array.from(edges),offset,reward:egpen};
 });
 // Maximize every nonnegative support direction over the possible suffixes.
 let last=new Float64Array(D),suffix=Array(n+1);suffix[n]=last;let boundSum=0;
 for(let i=n-1;i>=1;i--){
   const t=layers[i],next=new Float64Array(t.nkeys*D).fill(inf);let maxstep=0;
   for(let e=0;e<t.edges.length;e+=3){let src=t.edges[e]*D,dst=t.edges[e+1]*D,v=t.edges[e+2],c=costs[i][v],w=t.reward[e/3];if(last[dst]===inf)continue;
    for(let k=0;k<D;k++){const edgeTerm=w*weights[k];safe(edgeTerm);const add=c[k]+edgeTerm;safe(add);maxstep=Math.max(maxstep,Math.abs(add));const val=add+last[dst+k];if(val>next[src+k])next[src+k]=val;}
   }boundSum+=maxstep;safe(boundSum);suffix[i]=next;last=next;
 }
 const zero=Array.from({length:D},()=>0),total=zero.slice(),f=Array(n).fill(0),ruleMap=new Map(rules.map(r=>[r.pr.join(','),r]));
 const template=thresholds.map(t=>{const points=[...new Set(t)].sort((a,b)=>a-b),masks=points.map(v=>t.reduce((m,x,i)=>m|(x<=v?1<<i:0),0));return {points,masks};});
 // A common threshold cuts all variance boxes at once. Other thresholds retain
 // exactly the boxes compatible with this prefix and its suffix extrema.
 const same=[],diff=[];for(let i=0;i<D;i++)(template[i].points.length===1?same:diff).push(i);
 let visits=0,leaves=0,failed=0,minValue=Infinity,strictCuts=0,affineCuts=0;const examples=[];let lastActive=null;
 function newRule(rule,depth){for(const v of rule.forms)safe(Math.abs(v.offset)+v.coeff.reduce((s,c)=>s+(n-1)*Math.abs(c),0));const sums=rule.forms.map(v=>v.offset+f.reduce((s,j,d)=>s+(d<depth?j*v.coeff[d]:0),0));
 const vals=rule.forms.map(v=>{let tail=new Float64Array(1);const mem=Array(n+1);mem[n]=tail;
  for(let i=n-1;i>=depth;i--){const t=layers[i],now=new Float64Array(t.nkeys).fill(Infinity);
   for(let e=0;e<t.edges.length;e+=3){const i0=t.edges[e],i1=t.edges[e+1],j=t.edges[e+2],x=tail[i1]+v.coeff[i]*j;if(x<now[i0])now[i0]=x;}
   mem[i]=now;tail=now;
  }return mem;});return {rule,sums,vals};}
 const den=256*n*n;
 function visit(i,id,mask){
   if(!mask)return;visits++;if(visits>(options.visitCap||30000000))throw Error('visit limit '+visits);
   const suff=suffix[i],off=id*D;if(suff[off]===inf)return;
   for(const k of same)if(total[k]+suff[off+k]<template[k].points[0])return;
   for(const k of diff){const v=total[k]+suff[off+k],q=template[k];let x=0,y=q.points.length;while(x<y){const a=(x+y)>>1;if(q.points[a]<=v)x=a+1;else y=a;}if(!x||!(mask&=q.masks[x-1]))return;}
   const old=lastActive,rule=i===4?ruleMap.get(f.slice(1,4).join(',')):null;
   if(rule){if(rule.strict){strictCuts++;return;}lastActive=newRule(rule,i);}
   if(lastActive){const A=lastActive;
    for(let k=0;k<A.sums.length;k++)if(A.vals[k][i][id]===Infinity||BigInt(safe(A.sums[k]+A.vals[k][i][id]))*BigInt(den)>1000000000n*BigInt(L)){affineCuts++;lastActive=old;return;}
   }
   if(i===n){leaves++;let z=bound(f);if(z==null||z*den<=1e7*L){failed++;if(examples.length<12)examples.push(f.slice());}else minValue=Math.min(minValue,z);lastActive=old;return;}
   const t=layers[i];for(let e=t.offset[id];e<t.offset[id+1];e++){const v=t.edges[3*e+2],dst=t.edges[3*e+1],w=t.reward[e],c=costs[i][v];f[i]=v;
     for(let k=0;k<D;k++)total[k]+=c[k]+w*weights[k];
     if(lastActive)for(let k=0;k<lastActive.sums.length;k++)lastActive.sums[k]+=lastActive.rule.forms[k].coeff[i]*v;
     visit(i+1,dst,mask);
     if(lastActive)for(let k=0;k<lastActive.sums.length;k++)lastActive.sums[k]-=lastActive.rule.forms[k].coeff[i]*v;
     for(let k=0;k<D;k++)total[k]-=c[k]+w*weights[k];f[i]=0;
   }lastActive=old;
 }
 visit(1,0,(1<<tests.length)-1);
 return {L,visits,leaves,failed,minValue:Number.isFinite(minValue)?minValue:null,strictCuts,affineCuts,examples,planes:planes.length,directions:D,tests:tests.length,maxAbsolutePathScore:boundSum};
}
module.exports={runShell};
