const result = (function replay(){
"use strict";
const check=(x,msg)=>{if(!x)throw Error(msg)};
const pop=x=>{let s=0;while(x){x&=x-1;s++}return s};
const has=(m,e)=>Boolean(m&(1n<<BigInt(e)));
const bits=(m,n)=>Array.from({length:n},(_,i)=>i).filter(i=>(m>>i)&1);
function cube(n){
 const edges=[],id=new Map(),faces=[];
 for(let i=0;i<n;i++)for(let x=0;x<1<<n;x++)if(!(x&(1<<i))){id.set(`${i},${x}`,edges.length);edges.push({i,x,y:x^(1<<i)})}
 const eid=(i,x)=>id.get(`${i},${x&~(1<<i)}`);
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<1<<n;x++)if(!(x&((1<<i)|(1<<j)))){const es=[eid(i,x),eid(i,x^(1<<j)),eid(j,x),eid(j,x^(1<<i))];faces.push({i,j,x,es,mask:es.reduce((a,e)=>a|(1n<<BigInt(e)),0n)})}
 return {n,edges,faces,E:edges.length,K:1<<(n-1),valid:m=>faces.every(f=>(m&f.mask)!==f.mask)}
}
function counts(c,m){
 const d=Array(c.n).fill(0), v=Array.from({length:c.n},()=>Array(c.n).fill(0));let e=0,z=0;
 for(let h=0;h<c.E;h++)if(has(m,h)){e++;d[c.edges[h].i]++}
 for(const f of c.faces)if(!(m&f.mask)){z++;v[f.i][f.j]++;v[f.j][f.i]++}
 return {e,z,d,v}
}
const prices=[[0,1],[1,4],[1,1],[3,1],[7,3]];
const C={},Gs={},max={};let seed=20261209;
function rand(k){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%k}
for(let n=2;n<=5;n++){
 const c=C[n]=cube(n);let gs=[];
 if(n<=3){for(let q=0;q<2**c.E;q++){let m=BigInt(q);if(c.valid(m))gs.push(m)}}
 else{
  const seen=new Set();
  for(let t=0;t<24;t++){let order=Array.from({length:c.E},(_,i)=>i);for(let i=order.length-1;i>0;i--){let j=rand(i+1);[order[i],order[j]]=[order[j],order[i]]}
   let g=0n;for(const h of order){let x=g|(1n<<BigInt(h));if(c.valid(x))g=x}
   seen.add(g.toString());let e=order.find(h=>has(g,h));seen.add((g&~(1n<<BigInt(e))).toString());
  }
  if(n===4)seen.add(BigInt("0x4b9697a9").toString());
  if(n===5)for(const s of ["0xb6df79ef7a97e95ebff4","0xe9c7e73e53ed6fdef679"])seen.add(BigInt(s).toString());
  gs=[...seen].map(BigInt);for(const g of gs)check(c.valid(g),"seed validity")
 }
 Gs[n]=gs;
 if(n<=3)max[n]=prices.map(([A,B])=>Math.max(...gs.map(g=>{const {e,z}=counts(c,g);return B*(n-1)*e-4*A*z})));
}
const result={schema:1,graphs:Object.fromEntries(Object.keys(Gs).map(n=>[n,Gs[n].length])),prices,facet_identity_checks:0,centered_error_checks:0,literal_facet_checks:0,singleton_optimality_checks:0,conditional_identity_checks:0,block_candidates:0,block_feasible:0,parity_recombinations:0,global_deficit_checks:0,sharp_factor_checks:0,price_row_checks:0};
for(let n=2;n<=5;n++){
 const c=C[n], K=c.K, all=(1<<n)-1;
 for(const g of Gs[n]){
 const cnt=counts(c,g);
 if(n>=3){
 for(let S=1;S<=all;S++){
 const s=pop(S),m=n-s;if(m<2)continue;
 const sdirs=bits(S,n),out=all^S;
 let eo=0,zo=0,byE=new Map(),byZ=new Map();
 for(let e=0;e<c.E;e++)if(has(g,e)&&((out>>c.edges[e].i)&1)){eo++;const y=c.edges[e].x&S;byE.set(y,(byE.get(y)||0)+1)}
 for(const f of c.faces)if((out>>f.i&1)&&(out>>f.j&1)&&!(g&f.mask)){zo++;const y=f.x&S;byZ.set(y,(byZ.get(y)||0)+1)}
 // Reconstruct every facet independently in canonical local edge ordering.
 const old=bits(out,n),local=C[m];let eSum=0,zSum=0;
 for(let y=0;y<=all;y++)if((y&S)===y){
  let h=0n;for(let i=0;i<local.E;i++){const le=local.edges[i];let x=y;for(let a=0;a<m;a++)if(le.x>>a&1)x|=1<<old[a];let oi=c.edges.findIndex(q=>q.i===old[le.i]&&q.x===x);check(oi>=0,"edge lookup");if(has(g,oi))h|=1n<<BigInt(i)}
  check(local.valid(h),"facet not square free");const cc=counts(local,h);check(cc.e===(byE.get(y)||0)&&cc.z===(byZ.get(y)||0),"literal facet counts");eSum+=cc.e;zSum+=cc.z;result.literal_facet_checks++;
 }
 check(eSum===eo&&zSum===zo,"aggregate");
 for(let pr=0;pr<prices.length;pr++){
  const [A,B]=prices[pr], L=n*(n-1)*(n-2)*(m-1)*B*K, P=L*cnt.e/(n*K)-L*4*A*cnt.z/(B*n*(n-1)*K);
  const a=cnt.d.map(x=>L*x/K-L*cnt.e/(n*K));
  const cv=cnt.v.map((row,i)=>row.map((x,j)=>i===j?0:L*2*x/K-L*4*cnt.z/(n*(n-1)*K)));
  const b=cv.map(row=>row.reduce((u,w)=>u+w,0));const gg=a.map((x,i)=>x-2*A*b[i]/(B*(n-2)));
  check(gg.every(Number.isSafeInteger)&&gg.reduce((x,y)=>x+y,0)===0,"centered singleton");
  const zS=sdirs.reduce((x,i)=>x+b[i],0),internal=sdirs.reduce((x,i)=>x+sdirs.filter(j=>i<j).reduce((w,j)=>w+cv[i][j],0),0);
  const rhs=sdirs.reduce((x,i)=>x+a[i],0)-2*A*(zS-internal)/(B*(m-1));
  const literal=m*P-(L*eo/K-L*4*A*zo/(B*(m-1)*K));check(Number.isSafeInteger(rhs)&&rhs===literal,"priced facet identity");result.facet_identity_checks++;
  const sumg=sdirs.reduce((x,i)=>x+gg[i],0),correction=-2*A*((s-1)*zS-(n-2)*internal)/(B*(m-1)*(n-2));check(literal-sumg===correction,"exact higher-order correction");
  check(Math.abs(literal-sumg)*B*(m-1)<=5*A*s*(s-1)*L,"centered error");result.centered_error_checks++;
  if(n<=3){const raw=B*(n-1)*cnt.e-4*A*cnt.z;
   const d=L*max[m][pr]*2**s/(B*(m-1)*K)-(L*eo/K-L*4*A*zo/(B*(m-1)*K));
   const gap=L*max[m][pr]/(B*(m-1)*C[m].K)-L*m*max[n][pr]/(B*(n-1)*n*K);
   const parentDef=L*(max[n][pr]-raw)/(B*(n-1)*K);
   check(d>=0&&d-gap-(m/n)*parentDef===gg[sdirs[0]],"conditional marginal identity");result.conditional_identity_checks++;
   if(raw===max[n][pr]){check(d===gap+literal,"optimum deficit identity");result.singleton_optimality_checks++}
  }
 }
 }
 }
 // Recompute the raw priced gains of arbitrary block modifications. Blocks of 1-2 axes.
 for(let I=1;I<all;I++){
 const r=pop(I);if(r>2)continue;const outside=all^I,fibers=[];
 for(let y=0;y<=all;y++)if((y&outside)===y){
  let es=[];for(let h=0;h<c.E;h++){const e=c.edges[h];if((I>>e.i&1)&&((e.x&outside)===y))es.push(h)}
  const mask=es.reduce((u,h)=>u|(1n<<BigInt(h)),0n),fixed=g&~mask;
  const best=prices.map(([A,B])=>({score:B*(n-1)*cnt.e-4*A*cnt.z,graph:g}));
  for(let z=0;z<2**es.length;z++){
   let h=fixed;for(let j=0;j<es.length;j++)if(z>>j&1)h|=1n<<BigInt(es[j]);
   result.block_candidates++;if(!c.valid(h))continue;result.block_feasible++;
   let {e,z:v}=counts(c,h);
   for(let pr=0;pr<prices.length;pr++){const[A,B]=prices[pr],score=B*(n-1)*e-4*A*v;if(score>best[pr].score)best[pr]={score,graph:h}}
  }
  fibers.push({y,mask,best});
 }
 for(let pr=0;pr<prices.length;pr++){
  const [A,B]=prices[pr],base=B*(n-1)*cnt.e-4*A*cnt.z;
  let total=0,gs=[];
  for(let parity=0;parity<2;parity++){
   let h=g,delta=0;
   for(const f of fibers)if(pop(f.y)%2===parity){h=(h&~f.mask)|(f.best[pr].graph&f.mask);delta+=f.best[pr].score-base}
   check(c.valid(h),"parity recombination invalid");const cc=counts(c,h);check(B*(n-1)*cc.e-4*A*cc.z===base+delta,"parity gain additivity");result.parity_recombinations++;total+=delta;gs.push(delta);
  }
  check(Math.max(...gs)*2>=total,"half gain");
  if(n<=3){check(total<=2*(max[n][pr]-base),"global block deficit");result.global_deficit_checks++}
  if(n===2&&cnt.e===2&&cnt.z===0&&fibers.length===2&&total===2*B){check(max[n][pr]-base===B,"sharp half");result.sharp_factor_checks++}
 }
 }
 // Verify row replacement score and stationarity on exhaustive priced maxima.
 for(let i=0;i<n;i++){
  let h=g;for(let j=0;j<c.E;j++)if(c.edges[j].i===i){h&=~(1n<<BigInt(j));if(pop(c.edges[j].x)%2===0)h|=1n<<BigInt(j)}
  check(c.valid(h),"parity replacement");const q=counts(c,h),vi=cnt.v[i].reduce((u,w)=>u+w,0);
  check(q.e===cnt.e-cnt.d[i]+K/2&&q.z===cnt.z-vi,"row count");
  for(let pr=0;pr<prices.length;pr++){const[A,B]=prices[pr],score=B*(n-1)*cnt.e-4*A*cnt.z,delta=B*(n-1)*(K/2-cnt.d[i])+4*A*vi;check(B*(n-1)*q.e-4*A*q.z===score+delta,"row score");if(n<=3&&score===max[n][pr])check(delta<=0,"row stationarity");result.price_row_checks++}
 }
 }
}
check(result.sharp_factor_checks>0,"missing sharp example");
return result;
})();
console.log(JSON.stringify(result));
