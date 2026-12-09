"use strict";
function replay(){
"use strict";
const out={schema:1,graphs:{},row_masks:0,component_assignments:0,exact_polynomials:0,independent_set_bounds:0,strict_component_improvements:0,strict_axis_greedy_improvements_over_axis_matching:0,strict_component_price_improvements:0,max_components:0,first_strict_example:null};
const ck=x=>{if(!x)throw Error("assertion")};const pop=x=>{let n=0;while(x){x&=x-1;n++}return n};
let seed=5916;function rnd(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed}
for(let n=2;n<=5;n++){
const N=1<<n,E=[],F=[],idx=new Map();for(let x=0;x<N;x++)for(let i=0;i<n;i++)if(!(x>>i&1)){idx.set(x*n+i,E.length);E.push([x,i])}
const eid=(x,i)=>idx.get((x&~(1<<i))*n+i);
for(let x=0;x<N;x++)for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(!(x&(1<<i|1<<j)))F.push({i,j,e:[eid(x,i),eid(x^(1<<j),i),eid(x,j),eid(x^(1<<i),j)]});
const masks=F.map(f=>f.e.reduce((a,e)=>a|1n<<BigInt(e),0n)),full=(1n<<BigInt(E.length))-1n,valid=g=>masks.every(m=>(g&m)!==m),vac=g=>masks.filter(m=>(g&m)===0n).length,has=(g,e)=>Number(g>>BigInt(e)&1n);
let gs=[];if(n<=3){for(let g=0n;g<=full;g++)if(valid(g))gs.push(g)}else{for(let s=0;s<8;s++){let g=0n;let a=E.map((_,i)=>i);for(let i=a.length-1;i>0;i--){let j=rnd()%(i+1);[a[i],a[j]]=[a[j],a[i]]}for(let e of a){let h=g|1n<<BigInt(e);if(valid(h)&&(s%2===0||rnd()%4!==0))g=h}gs.push(g)}}
out.graphs[n]=gs.length;
for(let g of gs)for(let i=0;i<n;i++){
const sites=Array.from({length:N},(_,x)=>x).filter(x=>!(x>>i&1)),K=sites.length,si=new Map(sites.map((x,k)=>[x,k])),axes=Array.from({length:n},(_,j)=>j).filter(j=>j!==i);
const row=sites.map(x=>eid(x,i)),rowmask=row.reduce((a,e)=>a|1n<<BigInt(e),0n),L=[],Z=[],lmap=new Map();
for(let x of sites)for(let j of axes)if(!(x>>j&1)){let a=eid(x,j),b=eid(x^(1<<i),j),s=si.get(x),t=si.get(x^(1<<j));if(has(g,a)&&has(g,b)){lmap.set(a,[L.length,0]);lmap.set(b,[L.length,1]);L.push({a,b,s,t,j,p:pop(x)%2})}else if(!has(g,a)&&!has(g,b))Z.push({s,t})}
const H=[];for(let f of F)if(f.i!==i&&f.j!==i){let present=f.e.filter(e=>has(g,e));if(present.length&&present.every(e=>lmap.has(e)))H.push(present.map(e=>lmap.get(e)))}
const oldT=row.reduce((a,e,k)=>a|has(g,e)<<k,0),inside=(T,e)=>(T>>e.s&1)&&(T>>e.t&1),outside=(T,e)=>!(T>>e.s&1)&&!(T>>e.t&1);
const all=n<=4?Array.from({length:1<<K},(_,t)=>t):Array.from({length:24},()=>rnd()&((1<<K)-1));if(n===5)all.push(oldT);
const oldHorizontal=F.filter(f=>f.i!==i&&f.j!==i&&f.e.every(e=>!has(g,e))).length;
let bestAxis=Infinity,bestComp=Infinity;
for(let T of all){
const D=L.map((e,k)=>inside(T,e)?k:-1).filter(k=>k>=0),ds=new Set(D),z=Z.filter(e=>outside(T,e)).length,active=H.filter(f=>f.every(([k])=>ds.has(k)));
const parent=L.map((_,k)=>k);function root(k){while(parent[k]!==k)k=parent[k];return k}function join(k,l){parent[root(k)]=root(l)}
for(let f of active)for(let a=0;a<f.length;a++)for(let b=a+1;b<f.length;b++){let k=f[a][0],l=f[b][0];if(L[k].j===L[l].j){ck(L[k].p!==L[l].p);join(k,l)}}
const roots=[...new Set(D.map(root))],C=roots.length;if(C>12)continue;
out.row_masks++;out.max_components=Math.max(out.max_components,C);
const comp=new Map(D.map(k=>[k,roots.indexOf(root(k))])),caxis=roots.map(k=>L[k].j);
const h=Array(C).fill(0),W=Array.from({length:C},()=>Array(C).fill(0));let mean4=0;
for(let f of active){
 if(f.length===1){let [k,b]=f[0],u=comp.get(k),a=(L[k].p^b)?-1:1;mean4+=2;h[u]+=2*a}
 else if(f.length===2&&L[f[0][0]].j!==L[f[1][0]].j){let [k,b]=f[0],[l,d]=f[1],u=comp.get(k),v=comp.get(l),a=(L[k].p^b)?-1:1,bb=(L[l].p^d)?-1:1;ck(u!==v);mean4++;h[u]+=a;h[v]+=bb;W[u][v]+=a*bb;W[v][u]+=a*bb}
 else {ck(f.some(([k],a)=>f.some(([l],b)=>a!==b&&comp.get(k)===comp.get(l)&&L[k].p!==L[l].p)))}
}
let base=g&~rowmask;for(let k=0;k<K;k++)if(T>>k&1)base|=1n<<BigInt(row[k]);
let min=Infinity,axisMin=Infinity,sum=0;const values=[];
for(let phase=0;phase<(1<<C);phase++){
 let hgraph=base,sign=roots.map((_,u)=>(phase>>u&1)?-1:1),labels=L.map((e,k)=>ds.has(k)?e.p^(phase>>comp.get(k)&1):0);
 for(let k of D){let e=L[k];hgraph&=~(1n<<BigInt(labels[k]?e.b:e.a))}
 ck(valid(hgraph));let v=vac(hgraph)-oldHorizontal-z;ck(v===active.filter(f=>f.every(([k,b])=>labels[k]===b)).length);
 let val=mean4;for(let u=0;u<C;u++){val+=h[u]*sign[u];for(let w=u+1;w<C;w++)val+=W[u][w]*sign[u]*sign[w]}ck(val===4*v);
 values.push(val);sum+=val;min=Math.min(min,val);out.component_assignments++;out.exact_polynomials++;
 if(caxis.every((a,u)=>caxis.every((b,w)=>a!==b||sign[u]===sign[w])))axisMin=Math.min(axisMin,val);
}
ck(sum===mean4*(1<<C));ck(min<=axisMin);if(min<axisMin){out.strict_component_improvements++;if(!out.first_strict_example)out.first_strict_example={n,graph:g.toString(16),axis:i,T,C,axis_min:axisMin/4,component_min:min/4}}
let axisW=Array.from({length:n},()=>Array(n).fill(0));for(let u=0;u<C;u++)for(let v=u+1;v<C;v++){axisW[caxis[u]][caxis[v]]+=W[u][v];axisW[caxis[v]][caxis[u]]+=W[u][v]}
function matching(a){if(a.length<2)return 0;let [j,...rest]=a,best=matching(rest);for(let k of rest)best=Math.max(best,Math.abs(axisW[j][k])+matching(rest.filter(t=>t!==k)));return best}
const match4=mean4-matching(axes);ck(axisMin<=match4);
let bestGain=0;
for(let j of axes){
 const I=roots.map((_,u)=>u).filter(u=>caxis[u]===j),outside=roots.map((_,u)=>u).filter(u=>caxis[u]!==j);let gain=0,greedyTotal=0;
 for(let mask=0;mask<(1<<outside.length);mask++){
  let phase=0;for(let t=0;t<outside.length;t++)if(mask>>t&1)phase|=1<<outside[t];
  for(let u of I){let field=h[u];for(let v of outside)field+=W[u][v]*((phase>>v&1)?-1:1);gain+=Math.abs(field);if(field>0)phase|=1<<u;}
  greedyTotal+=values[phase];
 }
 const den=1<<outside.length;ck(greedyTotal===mean4*den-gain);ck(min*den<=greedyTotal);
 bestGain=Math.max(bestGain,gain/den);
 for(let u of I){let a=0;for(let mask=0;mask<den;mask++){let field=h[u];for(let t=0;t<outside.length;t++)field+=W[u][outside[t]]*((mask>>t&1)?-1:1);a+=Math.abs(field)}
 let m2=h[u]*h[u]+W[u].reduce((a,x)=>a+x*x,0);ck(3*a*a>=den*den*m2);ck(a>=den*Math.abs(h[u]));for(let v of outside)ck(a>=den*Math.abs(W[u][v]));out.independent_set_bounds++;}
}
if(mean4-bestGain<match4)out.strict_axis_greedy_improvements_over_axis_matching++;
let cost=4*(K-pop(T)+D.length+z);bestAxis=Math.min(bestAxis,cost+axisMin);bestComp=Math.min(bestComp,cost+min);
}
ck(bestComp<=bestAxis);if(bestComp<bestAxis)out.strict_component_price_improvements++;
}}
return out;
}
console.log(JSON.stringify(replay(),null,2));
