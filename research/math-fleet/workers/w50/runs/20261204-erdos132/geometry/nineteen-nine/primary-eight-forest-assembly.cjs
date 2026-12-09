'use strict';
const {table,solve,forestKey,layout,pop,bits}=require('./primary-eight-transversal-degrees.cjs');
const {search,forestCatalog}=require('./primary-eight-colored-forest.cjs');
const {graphOrbits}=require('./diameter-blocks.cjs');
const {setup}=require('./primary-eight-simultaneous-order.cjs');
function rimOrders(q,F,P){
 const t=F.filter(Boolean).length,comp=[],seen=new Set(),gap=Array(t),out=[];
 for(let j=0;j<t;j++)if(!seen.has(j)){const side=[],todo=[[j,0]];seen.add(j);while(todo.length){const [v,b]=todo.pop();side.push([v,b]);for(const y of bits(F[v],t))if(!seen.has(y)){seen.add(y);todo.push([y,1-b]);}}comp.push(side);}
 function align(i){if(i<comp.length){for(const g of q.gaps){if(comp[i].some(([v,b])=>P[v]&~q.gapMask[(g+4*b)%8]))continue;comp[i].forEach(([v,b])=>gap[v]=(g+4*b)%8);align(i+1);}return;}
  const sectors=Array.from({length:8},(_,j)=>gap.flatMap((g,k)=>g===j?[8+k]:[]));
  function visit(k,order){if(k===8){const pos=new Map(order.map((v,i)=>[v,i])),seg=[];
    for(let v=0;v<t;v++)for(const b of bits(F[v],t))if(v<b){let x=pos.get(v+8),y=pos.get(b+8);if(x>y)[x,y]=[y,x];seg.push([x,y]);}
    for(let a=0;a<seg.length;a++)for(let b=a+1;b<seg.length;b++){const [i,j]=seg[a],[u,v]=seg[b];if(i===u||i===v||j===u||j===v)continue;if((i<u&&u<j)===(i<v&&v<j))return;}out.push(order);return;}
   function append(rest,vec){if(!rest.length){visit(k+1,vec);return;}rest.forEach((v,j)=>append(rest.filter((_,a)=>a!==j),vec.concat(v)));}
   append(sectors[k],order.concat(k));}visit(0,[]);
 }align(0);return out;
}
function assemble(i,row,db,cat,extra=false){
 const D=graphOrbits(8,9,11)[i],q=layout(8,D),oldH=q.H.filter((_,j)=>row.H>>j&1),T=q.signed,I=T.map(t=>bits(t,8)),oldPairs=db.oldPairs,geom=setup();
 const dom=I.map(old=>{let h=oldPairs.reduce((s,[a,b],j)=>oldH.includes((1<<old[a])|(1<<old[b]))?s|1<<j:s,0);return [...cat[h].get(row.F+'/'+old.map(j=>row.w[j]).join('')).values()];});
 let changed=true;while(changed){changed=false;for(let a=0;a<I.length;a++)for(let b=0;b<I.length;b++)if(a!==b&&(T[a]&T[b])){
  const m=I[a].reduce((v,k,j)=>T[b]>>k&1?v|1<<j:v,0),n=I[b].reduce((v,k,j)=>T[a]>>k&1?v|1<<j:v,0),set=new Set(dom[b].map(o=>o.signature(n)));const d=dom[a].filter(o=>set.has(o.signature(m)));if(d.length!==dom[a].length){dom[a]=d;changed=true;}
 }}
 let left=0,right=0,min=Infinity;T.forEach((t,j)=>{let k=T.indexOf(255^t);if(k>=0&&dom[j].length*dom[k].length<min){min=dom[j].length*dom[k].length;left=j;right=k;}});
 const weight=(m,index)=>index.reduce((v,e,k)=>m>>k&1?v|1<<e:v,0),found=[],stats={catalogPairs:min,matched:0,rims:0,accepted:0},saved=new Set();
 const valid=new Set(q.patterns);
 for(const xa of dom[left])for(const xb of dom[right]){
  const A=xa.repr(),B=xb.repr(),t=A.F.filter(Boolean).length;if(t!==B.F.filter(Boolean).length)throw Error('different forest');
  const l=A.marks.map(v=>weight(v,I[left])),r=B.marks.map(v=>weight(v,I[right])),P=Array(11).fill(0),map=Array(11);
  const forest=[];for(let j=0;j<t;j++)for(const k of bits(A.F[j],t))if(j<k)forest.push([j,k]);
  function finish(){const code=A.F.join(',')+'/'+P.join(',');if(saved.has(code))return;saved.add(code);stats.matched++;
   const orders=rimOrders(q,A.F,P);for(const outer of orders){stats.rims++;const z=geom.classify(row.H,P,q,0,forest,{outer,diameters:extra?D:null});if(z.ok){stats.accepted++;found.push({P:P.slice(),F:A.F,outer});return;}}}
  function grow(j,used){if(j===11){finish();return;}const seen=new Set();for(let k=(j<t?0:t);k<(j<t?t:11);k++)if(!(used>>k&1)){
    if(j<t){if(pop(A.F[j])!==pop(B.F[k])||map.slice(0,j).some((v,a)=>((A.F[j]>>a)&1)!==((B.F[k]>>v)&1)))continue;}
    else{if(seen.has(r[k]))continue;seen.add(r[k]);}
    const m=l[j]|r[k];if(!valid.has(m))continue;
    if(j>=t&&P.slice(t,j).some((v,a)=>l[t+a]===l[j]&&v>m))continue;
    P[j]=m;map[j]=k;grow(j+1,used|1<<k);
   }}
  grow(0,0);
 }
 return {i,H:row.H,w:row.w,c:row.c,stats,found};
}
module.exports={assemble,rimOrders};
if(require.main===module){const [i,c]=process.argv.slice(2).map(Number),db=table(),cat=forestCatalog(db),r=search(i,db,cat,solve(i,db));
 for(const row of r.rows.filter(v=>v.c===c))console.log(JSON.stringify(assemble(i,row,db,cat)));}
