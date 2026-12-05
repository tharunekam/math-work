import fs from 'node:fs';
import assert from 'node:assert/strict';
function saturateGroups(lines,options={}){
 const pair=new Int16Array(133*133).fill(-1),rowId=new Int16Array(133*133).fill(-1),unique=[],seenLine=new Set();
 for(let r of lines){const k=r.slice().sort((a,b)=>a-b).join(',');if(seenLine.has(k))continue;seenLine.add(k);unique.push(r);let idx=unique.length-1;for(let j=0;j<3;j++){let a=r[j],b=r[(j+1)%3],c=r[(j+2)%3];if(pair[a*133+b]>=0&&pair[a*133+b]!==c)throw Error('pair');pair[a*133+b]=pair[b*133+a]=c;rowId[a*133+b]=rowId[b*133+a]=idx;}}
 const classes=[],parent=[],index=new Map(),visited=new Set();let unions=0,derived=0;
 function find(j){while(parent[j]!==j){parent[j]=parent[parent[j]];j=parent[j];}return j;}
 function closure(xs,keep=true){const vals=[...new Set(xs)],known=new Set(vals),steps=[];for(let b=1;b<vals.length&&vals.length<=13;b++)for(let a=0;a<b&&vals.length<=13;a++){let k=vals[a]*133+vals[b],c=pair[k];if(c>=0&&!known.has(c)){vals.push(c);known.add(c);if(keep)steps.push(rowId[k]);}}return {p:vals.sort((a,b)=>a-b),steps};}
 function keys(u){let ks=[];for(let k=2;k<u.length;k++)for(let j=1;j<k;j++)for(let i=0;i<j;i++){let a=u[i],b=u[j],c=u[k],abc=133*(133*a+b)+c;
  const ab=pair[a*133+b],ac=pair[a*133+c],bc=pair[b*133+c];if((ab>=0&&ab!==c)||(ac>=0&&ac!==b)||(bc>=0&&bc!==a))ks.push(-1-abc);
  for(let l=k+1;l<u.length;l++)ks.push(133*abc+u[l]);}
  return ks;
 }
 function place(row,x){
  const c=closure([...row,x]);const signature=c.p.join(',');if(visited.has(signature))return null;visited.add(signature);
  if(c.p.length>13)return {status:'overflow',origin:[row,x],points:c.p};
  let u={p:c.p,sources:[[row,x]],mergeProof:[]},id=classes.length;classes.push(u);parent.push(id);
  while(true){
   let ks=keys(u.p),other=-1,shared=null;
   for(let k of ks)if(index.has(k)){let j=find(index.get(k));if(j!==id){other=j;shared=k;break;}}
   if(other===-1){for(let k of ks)index.set(k,id);return null;}
   let v=classes[other];
   if(u.p.every(t=>v.p.includes(t))){parent[id]=other;return null;}
   if(v.p.every(t=>u.p.includes(t))){parent[other]=id;continue;}
   const full=closure([...u.p,...v.p]),src=u.sources.concat(v.sources);unions++;if(full.steps.length)derived++;
   if(full.p.length>13)return {status:'incompatible',left:u.p,right:v.p,points:full.p,shared:u.p.filter(x=>v.p.includes(x)),sources:src,merges:unions};
   parent[other]=id;u={p:full.p,sources:src};classes[id]=u;
  }
 }
 for(let r of unique)for(let x=0;x<133;x++)if(!r.includes(x)){const bad=place(r,x);if(bad)return bad;}
 const live=classes.flatMap((v,i)=>find(i)===i?[v]:[]),hist=Array(14).fill(0);for(let v of live)hist[v.p.length]++;
 return {status:'consistent',total:live.length,bySize:hist,unions,derived,groups:options.groups?live:null};
}
function forcedByEmbeddings(lines,models,includeDomains=false){
 const T=new Int16Array(133*133).fill(-1),I=new Int16Array(133*133).fill(-1);for(let i=0;i<lines.length;i++)for(let j=0;j<3;j++){let r=lines[i],a=r[j],b=r[(j+1)%3],c=r[(j+2)%3];if(T[a*133+b]>=0&&T[a*133+b]!==c)throw Error('nonlinear input');T[a*133+b]=T[b*133+a]=c;I[a*133+b]=I[b*133+a]=i;}
 const forbiddenTriple=new Uint8Array(133*133*133);
 function key3(a,b,c){if(a>b)[a,b]=[b,a];if(b>c)[b,c]=[c,b];if(a>b)[a,b]=[b,a];return (133*a+b)*133+c;}
 const templates=Object.values(models).map(M=>{const a=new Uint8Array(169);for(let r of M)for(let j=0;j<3;j++)a[13*r[j]+r[(j+1)%3]]=a[13*r[(j+1)%3]+r[j]]=r[(j+2)%3];return a;});
 function restrictions(steps,rels,n){
 const sets=new Uint16Array(n*n),im=new Int8Array(13),rev=new Int8Array(13).fill(-1);let count=0;
 for(let tar of templates)for(let a=0;a<13;a++)for(let b=0;b<13;b++)if(a!==b)for(let c=0;c<13;c++)if(a!==c&&b!==c&&tar[13*a+b]!==c){
   im[0]=a;im[1]=b;im[2]=c;let used=(1<<a)|(1<<b)|(1<<c),ok=true;
   for(let k=0;k<steps.length;k++){let [i,j]=steps[k],v=tar[13*im[i]+im[j]];if(used&(1<<v)){ok=false;break;}im[k+3]=v;used|=1<<v;}
   if(!ok)continue;for(let [i,j,k] of rels)if(tar[13*im[i]+im[j]]!==im[k]){ok=false;break;}if(!ok)continue;
   count++;for(let i=0;i<n;i++)rev[im[i]]=i;
   for(let j=1;j<n;j++)for(let i=0;i<j;i++){const z=rev[tar[13*im[i]+im[j]]];sets[n*i+j]|=1<<(z<0?13:z);}
   for(let i=0;i<n;i++)rev[im[i]]=-1;
 }
 return {count,sets:Array.from(sets)};
 }
 const points=new Uint32Array(133),pos=new Uint8Array(133),seenU=new Set(),patterns=new Map(),forced=new Map(),domains=new Map(),hits=[];
 let token=0;
 for(let ri=0;ri<lines.length;ri++){const row=lines[ri];for(let x=0;x<133;x++)if(!row.includes(x)){
  token++;let q=[row[0],row[1],x],steps=[];for(let i=0;i<3;i++){points[q[i]]=token;pos[q[i]]=i;}
  for(let j=1;j<q.length&&q.length<14;j++)for(let i=0;i<j&&q.length<14;i++){let y=T[133*q[i]+q[j]];if(y>=0&&points[y]!==token){points[y]=token;pos[y]=q.length;steps.push([i,j]);q.push(y);}}
  if(q.length>=14)return {status:'overflow',seed:[row[0],row[1],x],q};
  const signature=q.slice().sort((a,b)=>a-b).join(',');if(seenU.has(signature))continue;seenU.add(signature);
  let rel=[],ids=[];for(let j=1;j<q.length;j++)for(let i=0;i<j;i++){let y=T[133*q[i]+q[j]];if(y<0||pos[y]<=j)continue;rel.push([i,j,pos[y]]);ids.push(I[133*q[i]+q[j]]);}
  const key=rel.map(r=>r.join(',')).join(';');let m=patterns.get(key);if(!m){m=restrictions(steps,rel,q.length);patterns.set(key,m);}
  if(!m.count)return {status:'not embeddable',q,ids,seed:[row[0],row[1],x]};
  for(let j=1;j<q.length;j++)for(let i=0;i<j;i++)if(T[133*q[i]+q[j]]<0){
   let vals=m.sets[q.length*i+j];
   for(let v=0;v<q.length;v++)if(v!==i&&v!==j&&!(vals&(1<<v)))forbiddenTriple[key3(q[i],q[j],q[v])]=1;
   if(!(vals&(1<<13))){for(let v=0;v<133;v++)if(points[v]!==token)forbiddenTriple[key3(q[i],q[j],v)]=1;}
   if(vals&(1<<13))continue;
   const k=133*Math.min(q[i],q[j])+Math.max(q[i],q[j]),z=q.filter((_,t)=>(vals>>t)&1).sort((a,b)=>a-b);
   if(includeDomains){const record={z,q:q.slice(),ids:ids.slice(),seed:[row[0],row[1],x]};let cur=domains.get(k);if(!cur)domains.set(k,{possible:z,support:[record]});else{let keep=cur.possible.filter(v=>z.includes(v));if(keep.length<cur.possible.length){cur.possible=keep;cur.support.push(record);}}}
   if((vals&(vals-1))===0){let t=[q[i],q[j],z[0]].sort((a,b)=>a-b);const sk=t.join(',');if(!forced.has(sk))forced.set(sk,{r:t,q:q.slice(),seed:[row[0],row[1],x],ids:ids.slice()});}
  }
 }}
 if(includeDomains){
  for(let [k,d] of domains){if(!d.possible.length)return {status:'incompatible domains',pair:[Math.floor(k/133),k%133],support:d.support};if(d.possible.length===1){let t=[Math.floor(k/133),k%133,d.possible[0]].sort((a,b)=>a-b),sk=t.join(',');if(!forced.has(sk))forced.set(sk,{r:t,support:d.support});}}
 }
 const counts=new Uint16Array(133*133),last=new Uint8Array(133*133);let possible=0;
 for(let a=0;a<133;a++)for(let b=a+1;b<133;b++)if(T[133*a+b]<0)for(let c=b+1;c<133;c++)if(T[133*a+c]<0&&T[133*b+c]<0&&!forbiddenTriple[key3(a,b,c)]){possible++;for(const [x,y,z] of [[a,b,c],[a,c,b],[b,c,a]]){counts[133*x+y]++;last[133*x+y]=z;}}
 let histogram={},ones=[],empty=[];for(let a=0;a<133;a++)for(let b=a+1;b<133;b++)if(T[133*a+b]<0){let n=counts[133*a+b];histogram[n]=(histogram[n]||0)+1;if(!n)empty.push([a,b]);if(n===1)ones.push([a,b,last[133*a+b]].sort((x,y)=>x-y));}
 return {status:'consistent',forced:Array.from(forced.values()),restricted:domains.size,patterns:patterns.size,possible,histogram,ones,empty};
}
function lineIntersections(A,groups){
 const third=new Int16Array(133*133).fill(-1);for(let r of A)for(let i=0;i<3;i++){let a=r[i],b=r[(i+1)%3],c=r[(i+2)%3];third[133*a+b]=third[133*b+a]=c;}
 const by=new Map();for(let g=0;g<groups.length;g++){const v=groups[g].p;for(let j=2;j<v.length;j++)for(let i=1;i<j;i++)for(let k=0;k<i;k++){
  const a=v[k],b=v[i],c=v[j];if(third[133*a+b]>=0||third[133*a+c]>=0||third[133*b+c]>=0)continue;
  const code=133*(133*a+b)+c;if(!by.has(code))by.set(code,[g]);else by.get(code).push(g);
 }}
 const forcing=[],ambiguous=[];function join(p,q){let u=Array.from(new Set([...p,...q]));for(let j=1;j<u.length&&u.length<14;j++)for(let i=0;i<j&&u.length<14;i++){const x=third[133*u[i]+u[j]];if(x>=0&&!u.includes(x))u.push(x);}return u.sort((a,b)=>a-b);}
 for(let [key,list] of by)if(list.length>=2){
  const r=[(key/(133*133))|0,(key/133|0)%133,key%133];let proof=null;
  for(let j=1;j<list.length&&!proof;j++)for(let i=0;i<j&&!proof;i++){let p=groups[list[i]],q=groups[list[j]],h=join(p.p,q.p);if(h.length>13)proof={r,origins:[p.sources,q.sources],sets:[p.p,q.p],joint:h};}
  if(proof)forcing.push(proof);else ambiguous.push({r,planes:list.length});
 }
 return {forcing,ambiguous};
}
const read=p=>fs.readFileSync(new URL(p,import.meta.url),'utf8');
const A=read('ambient-lines.txt').trim().split(/\n/).map(l=>l.trim().split(/\s+/).map(Number));
const models=Object.fromEntries(Object.entries(JSON.parse(read('../fifteen-line-decoding/systems.json'))).map(([k,v])=>[k,v.lines]));
const c=saturateGroups(A,{groups:true});assert.equal(c.status,'consistent');assert.equal(c.total,28476);assert.equal(c.unions,0);
const d=forcedByEmbeddings(A,models,true);assert.equal(d.status,'consistent');assert.equal(d.possible,258412);assert.deepEqual(d.ones,[]);assert.deepEqual(d.empty,[]);
const l=lineIntersections(A,c.groups);assert.equal(l.forcing.length,22);assert.equal(l.ambiguous.length,0);
console.log(JSON.stringify({maximal:c.total,countsBySize:c.bySize,rootedAndExternalHullCount:c.bySize[13],restrictedPairs:d.restricted,survivingPhysicalTriples:d.possible,fixedTriplesFromPairIntersections:l.forcing.map(v=>v.r)},null,2));
