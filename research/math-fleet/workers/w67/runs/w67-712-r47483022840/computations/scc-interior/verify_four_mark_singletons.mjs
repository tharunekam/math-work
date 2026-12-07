function singletonModels(){const list=[];for(let a=1;a<16;a++)for(let b=a+1;b<16;b++)for(let c=b+1;c<16;c++){
 const m=[a,b,c],rows=[0,1,2,3].map(i=>m.reduce((s,t,k)=>s|((t&(1<<i))?0:1<<k),0));if(!rows.includes(0)&&new Set(rows).size===4)list.push(m);}return list;}
function certify(m,D,mission,limit=1e7){const unit=[1,2,4,8],ns=m.filter(x=>!unit.includes(x)),labels=unit.concat(ns),N=labels.length,M=m.map(x=>labels.indexOf(x)),deg=x=>x.toString(2).replaceAll('0','').length,ids=[0,1,2,3];
const all=labels.map((_,i)=>i),remaining=Array.from({length:15},(_,i)=>i+1).filter(v=>!labels.includes(v));
const code=Array.from({length:16},(_,i)=>all.filter(j=>labels[j]&i)),square=(u,v)=>ids.flatMap(i=>ids.flatMap(j=>((u&(1<<i))&&!(v&(1<<i))&&(v&(1<<j))&&!(u&(1<<j)))?[[i,j]]:[]));
const eMask=(i,j)=>M.filter((k,z)=>!!(m[z]&(1<<i))!==!!(m[z]&(1<<j)));
const known=all.flatMap(i=>all.filter(j=>j<i).map(j=>[i,j,square(labels[i],labels[j]).map(([a,b])=>eMask(a,b))]));
const optional=remaining.map(v=>all.map(i=>square(v,labels[i]).map(([a,b])=>eMask(a,b))));
const stats={nodes:0,depth:0,leaves:{linear:0,price:0,square:0}};const close=k=>{stats.leaves[k]++;};
const ceil=(a,b)=>{if(!Number.isSafeInteger(a)||!Number.isSafeInteger(b)||b<=0)throw Error("invalid ceiling");return Math.ceil(a/b)};
function visit(l,h,depth){stats.nodes++;stats.depth=Math.max(stats.depth,depth);if(stats.nodes>limit)throw Error("node cap");
for(let rep=0;rep<5;rep++){const before=l.join(",")+"/"+h.join(",");
 for(let i=1;i<3;i++){l[i]=Math.max(l[i],l[i+1]);h[i+1]=Math.min(h[i+1],h[i]);}
 const sum=unit.reduce((s,v,k)=>s+h[k],0);
 for(const i of ids)l[i]=Math.max(l[i],2*D-sum+h[i]);if(sum<=2*D)return close("linear");
 for(const i of ids){const j=code[1<<i],used=j.reduce((s,k)=>s+l[k],0);if(used>D)return close("linear");
 for(const k of j)h[k]=Math.min(h[k],D-used+l[k]);}
 if(h[0]>0){l[2]=Math.max(l[2],Math.floor(D*D/(4*h[0])));l[1]=Math.max(l[1],l[2]);}if(h[2]>0)l[0]=Math.max(l[0],Math.floor(D*D/(4*h[2])));
 if(l.some((v,i)=>v>h[i]))return close("linear");
 const slack=unit.reduce((s,v,k)=>s+h[k],0)-2*D-ns.reduce((s,v,j)=>s+(deg(v)-2)*l[j+4],0);if(slack<=0)return close("linear");
 const k8=Math.min(2*D*D,12*D*slack),strong=(i,j)=>8*l[i]*l[j]>k8||(Math.min(i,j)===0&&Math.max(i,j)<=2);
 const ee=(ks)=>ks.reduce((t,i)=>t+h[i],0);
 for(const [i,j,es] of known){if(!strong(i,j))continue;
 if(!(labels[i]&labels[j])&&labels.includes(labels[i]|labels[j]))return close("square");
 for(const e of es)if(8*Math.min(l[i],l[j])>3*ee(e))return close("square");
 }
 function covered(mask){const vs=ids.filter(i=>mask&(1<<i));return vs.length>=2&&vs.every((i,a)=>vs.slice(0,a).every(j=>strong(i,j)));}
 if(ns.some(covered))return close("square");
 const caps=ids.map(i=>D-code[1<<i].reduce((t,j)=>t+l[j],0));
 const top=remaining.map((v,z)=>{if(covered(v))return 0;let t=Math.min(D/2,...ids.filter(i=>v&(1<<i)).map(i=>caps[i]));
 for(const i of all){if(!l[i])continue;const cheap=ceil(k8,8*l[i]);if(!(v&labels[i])&&labels.includes(v|labels[i]))t=Math.min(t,cheap);
 for(const e of optional[z][i]){const edge=ceil(3*ee(e),8);if(l[i]>edge)t=Math.min(t,Math.max(edge,cheap));}}
 return t;});
 const markedMax=h.reduce((t,v)=>t+v,0);let best=2*top.reduce((t,v)=>t+v,0);
 for(let mask=1;mask<16;mask++)for(const price of [1,2]){
  let b=price*ids.reduce((s,i)=>s+((mask&(1<<i))?caps[i]:0),0);
  b+=remaining.reduce((s,v,i)=>s+Math.max(0,2-price*deg(v&mask))*top[i],0);best=Math.min(best,b);
 }
 if(2*markedMax+best<=6*D)return close("price");
 if(before===l.join(",")+"/"+h.join(","))break;
}
let choice=-1,gap=0;for(let j=0;j<N;j++){const w=h[j]-l[j];if(w>gap){gap=w;choice=j;}}
if(gap<=1)throw Error("unresolved "+JSON.stringify({m,l,h}));const mid=Math.floor((l[choice]+h[choice])/2),left=h.slice(),right=l.slice();left[choice]=mid;right[choice]=mid;visit(l.slice(),left,depth+1);visit(right,h.slice(),depth+1);}
let l=all.map(()=>0),h=all.map(()=>D/2);l[0]=D/2;h[0]=mission==="unmarked"?D:(mission==="fourFifths"?Math.ceil(4*D/5):Math.ceil(5*D/6));
visit(l,h,0);if(Object.values(stats.leaves).reduce((a,b)=>a+b,0)*2!==stats.nodes+1)throw Error("incomplete tree");return stats;}
const cases=singletonModels();
if(cases.length!==128)throw Error("mask cardinality");
const exceptional=m=>m.join(",")==="1,6,10";
const partitions=[["unmarked",cases.filter(m=>!m.includes(1))],["fiveSixths",cases.filter(m=>m.includes(1)&&!exceptional(m))],["fourFifths",cases.filter(exceptional)]];
const rec={coefficient:8,hypotheses:["three B marks","four A marks","B > 3"],counts:partitions.map(([tag,ms])=>[tag,ms.length]),grids:[]};
for(const D of [120,240]){
 const rows=[];
 for(const [mission,models] of partitions)for(const m of models)rows.push({mission,m,...certify(m,D,mission)});
 rec.grids.push({denominator:D,totalNodes:rows.reduce((s,o)=>s+o.nodes,0),rows});
}
rec.extra={denominator:480,...certify([1,6,10],480,"fourFifths")};
console.log(JSON.stringify(rec,null,2));

