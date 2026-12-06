// Independent per-pair coordinate enumeration and queue-based local consistency replay.
export function verifyShapeArc(g,rows,nonshort,equations,tree,grouping) {
 const N=g.N,model=[],domains=[],fixed=new Map(g.hosts.map(h=>[h.support,h.id])),index=new Map(),groups=[];
 const secants=p=>{const q=new Set();for(let j=1;j<p.length;j++)for(let i=0;i<j;i++){q.add(g.rep[g.sub(p[j],p[i])]);q.add(g.rep[g.add(p[j],p[i])]);}return q;};
 for(let s=0;s<rows.length;s++){const dir=new Map(),d=[],ids=[];for(const h of rows[s]){
  if(fixed.has(s)&&fixed.get(s)!==h.id)continue;
  const short=new Set([1,...h.cells.filter(x=>!x[1]).map(x=>x[0])]);let z;do{z=short.size;for(const[a,b]of equations)if(short.has(a)||short.has(b)){short.add(a);short.add(b);}}while(z!==short.size);
  const p=[...short].sort((a,b)=>a-b),long=h.cells.filter(x=>x[1]).map(x=>x[0]),sec=secants(p);
  if(p.some(x=>nonshort[x]||g.D[x]>0||long.includes(x)||sec.has(x)))continue;
  const axes=h.cells.map(x=>x[0]),signature=JSON.stringify([axes,p]);let k=dir.get(signature);
  if(k===undefined){k=model.length;dir.set(signature,k);d.push(k);ids.push([h.id]);index.set(k,ids[ids.length-1]);model.push({s,axes,p,sec,long});}else index.get(k).push(h.id);
 }groups.push(ids);domains.push(d);}
 if(JSON.stringify(groups)!==JSON.stringify(grouping))throw Error('signed model grouping failed');
 const size=model.length,words=Math.ceil(size/32),pair=new Uint32Array(size*words);
 const masks=model.map(h=>{const f=new Uint8Array(N);for(const x of h.axes)f[x]|=1;for(const x of h.p)f[x]|=2;for(const x of h.long)f[x]|=4;for(const x of h.sec)f[x]|=8;return f;});
 for(let i=0;i<size;i++){const x=model[i],a=masks[i];for(let j=0;j<i;j++){const y=model[j],b=masks[j];if(x.s===y.s)continue;
 let n=0,ok=true;for(const d of x.axes)if(b[d]&1){if(++n===2||(a[d]|b[d])&4){ok=false;break;}}
 if(!ok||x.p.some(d=>b[d]&12)||y.p.some(d=>a[d]&12))continue;
 pair[i*words+(j>>5)]|=1<<(j&31);pair[j*words+(i>>5)]|=1<<(i&31);}}
 const compatible=(a,b)=>!!(pair[a*words+(b>>5)]&(1<<(b&31)));
 const audit={branch_nodes:0,empty_leaves:0,unresolved:0,deepest:0};
 function replay(C,P,cons,path,chosen){
  if(cons[0]==='pending'){audit.unresolved++;return false;}
  const F=new Set([1]);for(const k of chosen)for(const t of model[k].p)F.add(t);const blocked=secants([...F]);let possible=F.size<=112&&[...F].every(x=>!blocked.has(x));
  const U=C.map((r,s)=>P.has(s)?r:r.filter(k=>model[k].p.every(v=>!blocked.has(v))));const queue=U.map((_,i)=>i);let at=0;const pending=new Set(queue);
  while(possible&&at<queue.length){const t=queue[at++];pending.delete(t);if(!U[t].length){possible=false;break;}
   for(let s=0;s<U.length;s++)if(s!==t){const consis=U[s].filter(k=>U[t].some(l=>compatible(k,l)));if(consis.length<U[s].length){U[s]=consis;if(!consis.length){possible=false;break;}if(!pending.has(s)){queue.push(s);pending.add(s);}}}}
  audit.deepest=Math.max(audit.deepest,chosen.length);
  if(cons[0]==='rejected'){if(possible)throw Error('claimed contradiction survives at '+path.join('/'));audit.empty_leaves++;return true;}
  if(!possible)throw Error('pruning differs from complete branch certificate');
  if(cons[0]==='feasible'){if(P.size!==U.length||chosen.length!==U.length)throw Error('incomplete cap placement');audit.unresolved++;return false;}
  if(cons[0]!=='empty'&&cons[0]!=='open')throw Error('unrecognized proof node');
  const[,s,choices,kids]=cons;if(P.has(s)||JSON.stringify(U[s])!==JSON.stringify(choices)||kids.length>choices.length)throw Error('missing native shape');
  audit.branch_nodes++;const next=new Set(P);next.add(s);let all=kids.length===choices.length;
  for(let i=0;i<kids.length;i++){const q=choices[i],sub=U.slice();sub[s]=[q];if(!replay(sub,next,kids[i],[...path,[s,q]],[...chosen,q]))all=false;}
  if(cons[0]==='empty'&&!all)throw Error('incomplete case recorded as empty');return all;
 }
 audit.exhausted=replay(domains,new Set(),tree,[],[]);return audit;
}
