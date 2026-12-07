import {readFileSync} from "node:fs";
import {q,period,data,labels,add,minus,logarithmTable} from "./field-presentation-ranks.mjs";
function readModels(path,size) {
 const lines=readFileSync(path,"utf8").trimEnd().split("\n");
 const rows=lines.map(line=>{
  const w=line.split(/\s+/).map(Number),id=w.shift();
  if(w.length!==26||!Number.isInteger(id))throw Error("Invalid host table");
  return [id,Array.from({length:13},(_,i)=>[w[2*i],w[2*i+1]])];
 });
 if(rows.length!==size||new Set(rows.map(r=>r[0])).size!==size)throw Error("Wrong native roster");
 return rows;
}
function groupRows(input) {
 const out=new Map();
 for(const[id,tab]of input){const extra=tab.filter(([d])=>!labels.has(d)),key=extra.map(v=>v[0]).join(',');
  if(!out.has(key))out.set(key,{axis:extra.map(v=>v[0]),rows:[]});
  out.get(key).rows.push({id,values:extra.map(v=>v[1])});
 }return [...out.values()];
}
function twoHostScreen(p,field,G1,G2) {
 const {exp,log}=field,power=new Uint16Array(2*period);power.set(exp);power.set(exp,period);
 const mul=(a,b)=>a&&b?power[log[a]+log[b]]:0,div=(a,b)=>{if(!b)throw Error('zero denominator');return a?power[period+log[a]-log[b]]:0;},sub=(a,b)=>add(a,minus[b]);
 const sq=Uint16Array.from({length:q},(_,k)=>mul(k,k));const anchors=[0,...data.map(r=>r[0])],nodes=anchors.map(x=>sq[x]),c=[0,...data.map(r=>r[1])];
 for(let k=1;k<c.length;k++)for(let j=c.length-1;j>=k;j--)c[j]=div(sub(c[j],c[j-1]),sub(nodes[j],nodes[j-k]));
 const base=new Uint16Array(q),van=new Uint16Array(q);for(let x=0;x<q;x++)if(x<=minus[x]){
  const z=sq[x];let v=c.at(-1),u=1;
  for(let i=c.length-2;i>=0;i--)v=add(c[i],mul(v,sub(z,nodes[i])));
  for(const y of nodes)u=mul(u,sub(z,y));base[x]=base[minus[x]]=v;van[x]=van[minus[x]]=u;
 }
 const prepare=Gs=>Gs.map(({axis,rows})=>({axis,rows:rows.map(({id,values})=>({id,values,res:Uint16Array.from(values,(v,j)=>div(sub(v,base[axis[j]]),van[axis[j]]))}))}));
 const left=prepare(G1),right=prepare(G2),freeAxes=Array.from({length:q-1},(_,i)=>i+1).filter(x=>x<minus[x]&&!labels.has(x));
 const counts=[0,0,0,0,0],hits={},terminals=[];
 for(const A of left)for(const B of right){
  const common=A.axis.filter(d=>B.axis.includes(d));if(common.length>1)throw Error('unhandled higher-dimensional overlap');
  const commonA=common.length?A.axis.indexOf(common[0]):-1,commonB=common.length?B.axis.indexOf(common[0]):-1;
  const a=A.rows.filter(r=>commonA<0||r.values[commonA]===0),b=B.rows.filter(r=>commonB<0||r.values[commonB]===0);
  counts[0]+=A.rows.length*B.rows.length-a.length*b.length;
  if(!a.length||!b.length)continue;
  const dx=[...A.axis,...B.axis.filter((d,i)=>i!==commonB)],z=dx.map(x=>sq[x]),L=z.length;
  let ra,rb,bySum,evaluate;
  if (process.argv.includes("--newton")) {
  // Independent divided-difference representation of the small residual polynomial.
  const invDiff=Array.from({length:L},()=>new Uint16Array(L));
  for(let gap=1;gap<L;gap++)for(let j=gap;j<L;j++)invDiff[gap][j]=div(1,sub(z[j],z[j-gap]));
  const packed=(r,indices)=>{
   const w=new Uint16Array(L);for(const [target,source]of indices)w[target]=r.res[source];
   for(let gap=1;gap<L;gap++)for(let j=L-1;j>=gap;j--)w[j]=mul(sub(w[j],w[j-1]),invDiff[gap][j]);
   return {r,w,sum:w[L-1]};
  };
  const ii=A.axis.map((_,i)=>[i,i]),jj=B.axis.map((d,i)=>[dx.indexOf(d),i]).filter((_,i)=>i!==commonB);
  ra=a.map(r=>packed(r,ii));rb=b.map(r=>packed(r,jj));bySum=new Map;
  for(const r of rb){if(!bySum.has(r.sum))bySum.set(r.sum,[]);bySum.get(r.sum).push(r);}
  evaluate=(x,l,r)=>{
    let v=add(l.w[L-1],r.w[L-1]);
    for(let j=L-2;j>=0;j--)v=add(add(l.w[j],r.w[j]),mul(v,sub(sq[x],z[j])));
    return add(base[x],mul(van[x],v));
  };

  } else {
  const opposite=Uint16Array.from(z,(v,i)=>{let den=1;for(let j=0;j<L;j++)if(j!==i)den=mul(den,sub(v,z[j]));return div(1,den);});
  const packed=(r,indices)=>{const w=new Uint16Array(L);let sum=0;for(const [target,source]of indices){w[target]=mul(r.res[source],opposite[target]);sum=add(sum,w[target]);}return {r,w,sum};};
  const ii=A.axis.map((_,i)=>[i,i]),jj=B.axis.map((d,i)=>[dx.indexOf(d),i]).filter((_,i)=>i!==commonB);
  ra=a.map(r=>packed(r,ii));rb=b.map(r=>packed(r,jj));bySum=new Map;
  for(const r of rb){if(!bySum.has(r.sum))bySum.set(r.sum,[]);bySum.get(r.sum).push(r);}
  const cache=new Array(q);
  function coefficients(x){
   const k=Math.min(x,minus[x]);if(cache[k])return cache[k];
   const t=sq[k],node=z.indexOf(t);if(node>=0)return cache[k]={node};
   let prod=van[k];for(const el of z)prod=mul(prod,sub(t,el));
   return cache[k]={node:-1,w:Uint16Array.from(z,el=>div(prod,sub(t,el)))};
  }
  evaluate=(x,l,r)=>{
   if(!van[x])return base[x];
   const C=coefficients(x);if(C.node>=0){
    const loc=C.node,axis=dx[loc],lo=A.axis.indexOf(axis);
    return lo>=0?l.r.values[lo]:r.r.values[B.axis.indexOf(axis)];
   }
   let f=base[x];for(let k=0;k<L;k++)f=add(f,mul(C.w[k],add(l.w[k],r.w[k])));return f;
  };

  }
  for(const l of ra){
   const cases=(L===20)?(bySum.get(minus[l.sum])||[]):rb;
   if(L===20)counts[1]+=rb.length-cases.length;
   for(const r of cases){
    if(L===19)counts[2]++;else counts[3]++;let hit=false;
    for(const x of freeAxes){const t=evaluate(x,l,r);if(!t)continue;
     for(const y of [add(x,t),sub(x,t)]){const w=evaluate(y,l,r);if(w===t)continue;
      hits[x]=(hits[x]||0)+1;hit=true;break;}
     if(hit)break;
    }
    if(!hit){counts[4]++;terminals.push([l.r.id,r.r.id]);}
   }
  }
 }
 return {p,counts,hits,terminals};
}
function normalPresentations() {
 const standard=logarithmTable(11), E=standard.exp,L=standard.log;
 const cube=x=>x?E[(3*L[x])%period]:0;
 const multiply=(x,y)=>x&&y?E[(L[x]+L[y])%period]:0;
 const seen=new Set(), fields=[];
 for(let u=1;u<q;u++){
  if(seen.has(u))continue;
  const conjugates=[];let a=u;
  for(let j=0;j<7;j++){conjugates.push(multiply(a,E[(period-L[u])%period]));seen.add(a);seen.add(minus[a]);a=cube(a);}
  if(a!==u)throw Error('wrong Frobenius order');
  const value=new Uint16Array(q),inverse=new Int16Array(q).fill(-1);
  let invertible=true;
  for(let v=0;v<q;v++){
   let y=0,indices=v;for(let j=0;j<7;j++){let c=indices%3;if(c)y=add(y,c===1?conjugates[j]:minus[conjugates[j]]);indices=Math.floor(indices/3);}
   if(inverse[y]!==-1){invertible=false;break;}
   inverse[y]=v;value[v]=y;
  }
  if(!invertible)continue;
  const exp=Uint16Array.from(E,x=>inverse[x]),log=Int16Array.from(value,x=>L[x]);
  fields.push([u,{exp,log}]);
 }
 if(fields.length!==104)throw Error('incomplete signed Frobenius orbit domain');
 return fields;
}

function independentNormalPresentations() {
 const standard=logarithmTable(11),E=standard.exp,L=standard.log;
 const cube=x=>x?E[3*L[x]%period]:0;
 const axisClasses=new Map;
 for(let u=3;u<q;u++){
  const rows=[u];for(let k=1;k<7;k++)rows.push(cube(rows[k-1]));
  let trace=0;for(const a of rows)trace=add(trace,a);
  if(trace===0)continue;
  if(trace!==1&&trace!==2)throw Error('invalid trace');
  const rep=Math.min(...rows,...rows.map(x=>minus[x]));
  axisClasses.set(rep,rep);
 }
 if(axisClasses.size!==104)throw Error('wrong trace-normal quotient');
 return [...axisClasses.keys()].sort((a,b)=>a-b).map(u=>{
  let col=u;
  const coordinates=Array(7);
  for(let j=0;j<7;j++){coordinates[j]=E[(period+L[col]-L[u])%period];col=cube(col);}
  const image=new Uint16Array(q);
  for(let j=0,step=1;j<7;j++,step*=3){
    for(let n=0;n<step;n++){
     image[n+step]=add(image[n],coordinates[j]);image[n+2*step]=add(image[n],minus[coordinates[j]]);
    }
  }
  const inverse=new Int16Array(q).fill(-1);
  for(let x=0;x<q;x++){if(inverse[image[x]]!==-1)throw Error('rank not seven');inverse[image[x]]=x;}
  return [u,{exp:Uint16Array.from(E,a=>inverse[a]),log:Int16Array.from(image,a=>L[a])}];
 });
}
const G1=groupRows(readModels(process.argv[2],515));
const G2=groupRows(readModels(process.argv[3],696));
const presentations=[];
if(process.argv.includes("--normal")) presentations.push(...(process.argv.includes("--newton") ? independentNormalPresentations() : normalPresentations()));
else for(let p=1;p<q;p++){const f=logarithmTable(p);if(f)presentations.push([p,f]);}
for(const [p,field] of presentations) {
 const r=twoHostScreen(p,field,G1,G2);
 console.log([p,...r.counts,...Object.entries(r.hits).map(([x,n])=>x+":"+n)].join(" "));
 if(r.terminals.length) throw Error("A signed polynomial survived");
}
