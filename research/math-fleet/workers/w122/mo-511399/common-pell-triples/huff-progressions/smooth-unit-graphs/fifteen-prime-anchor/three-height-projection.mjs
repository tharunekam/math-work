export function threePlan(anchor,lower,common) {
 const heights=anchor.heights.map(([h,d])=>[h,Number(d)]),rows=[];
 const counts=common.enumerateSupported(heights,anchor.sieve.moduli,3,h=>rows.push(h.slice(0,3)));
 const mods=[64,128,256,512,81,243,125,625,343,121,169,289,361,529,841,961,1369,1681,1849,2209,2809,3481,3721,67,71,73,79,83,89,97,101,103,107,109,113],assign=new Array(rows.length).fill(0);
 for(const m of mods){
   const words=Math.ceil(m/32),ms=heights.map(([h,d])=>{
     const values=new Uint8Array(m),v=new Uint32Array(words);
     for(let y=0;y<m;y++)values[(d%m)*y*y%m]=1;
     for(let c=0;c<m;c++)if(values[(1+(h%m)*c)%m])v[c>>5]|=1<<(c%32);
     return v;
   });
   for(let i=0;i<rows.length;i++){
     if(assign[i])continue;
     const [a,b,c]=rows[i].map(j=>ms[j]);let ok=false;
     for(let k=0;k<words;k++)if(a[k]&b[k]&c[k]){ok=true;break;}
     if(!ok)assign[i]=-m;
   }
 }
 const by=new Map(lower.map((v,i)=>[JSON.stringify(v.triple),i+1])),splits=[],todo=[],seen=new Map(),kernels=new Map(),normalized=[];
 for(let i=0;i<rows.length;i++){
   const raw=rows[i].map(j=>heights[j]),g=raw.map(a=>a[0]).reduce(common.gcd),t=raw.map(([h,d])=>[h/g,d]);normalized.push({g,t});
   if(assign[i])continue;
   const k=JSON.stringify(t);if(by.has(k)){assign[i]=by.get(k);continue;}
   const cls=t.map(([h,d])=>{if(!kernels.has(h))kernels.set(h,common.heightKernel(h));return common.field(kernels.get(h),BigInt(d));});
   const pair=[[0,1],[0,2],[1,2]].find(([a,b])=>cls[a]===cls[b]);
   if(pair){assign[i]=-10000-splits.length;splits.push({i,pair,...common.splitSolutions(t,pair)});continue;}
   if(!seen.has(k)){seen.set(k,todo.length);todo.push({t,rows:[]});}todo[seen.get(k)].rows.push(i);
 }
 return {counts,assign,splits,todo,normalized};
}

export function finishProjection(plan,lower,records,common,maximumCoefficient=2){
 const lookup=new Map(plan.todo.map((q,j)=>[JSON.stringify(q.t),j])),models=new Map(),frequency={};
 for(let i=0;i<plan.assign.length;i++){
   const a=plan.assign[i],{g,t}=plan.normalized[i];let candidates=[];
   if(a>0)candidates=lower[a-1].answer.solutions;
   else if(a<=-10000)candidates=plan.splits[-10000-a].solutions;
   else if(a===0){const r=records[lookup.get(JSON.stringify(t))];candidates=r===null?[]:r[7];}
   const coefficients=candidates.map(BigInt).filter(n=>n>0n&&n%BigInt(g)===0n&&common.exact(t,n)).map(n=>String(n/BigInt(g))).sort((x,y)=>Number(BigInt(x)-BigInt(y)));
   const key=coefficients.join(',');frequency[key]=(frequency[key]||0)+1;
   for(const c of coefficients){
     if(BigInt(c)<=BigInt(maximumCoefficient))continue;
     if(!models.has(c))models.set(c,new Set());
     for(const [h] of t)models.get(c).add(g*h);
   }
 }
 return {counts:plan.counts,frequency,positive:Object.fromEntries([...models].map(([c,s])=>[c,[...s].sort((a,b)=>a-b)])),local:plan.assign.filter(a=>a<0&&a>-10000).length,splitRows:plan.splits.length,reusedRows:plan.assign.filter(a=>a>0).length,newRows:plan.todo.length};
}
