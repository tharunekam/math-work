'use strict';
const fs=require('node:fs'),{gunzipSync}=require('node:zlib'),{createHash}=require('node:crypto');
function saturatedNeighbors(raw,indices,requireSaturated=true){
 const n=18,T=[],idx=new Uint16Array(n*n*n);
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){const h=T.length;T.push([i,j,k]);for(const [a,b,c] of [[i,j,k],[j,i,k],[i,k,j],[k,i,j],[j,k,i],[k,j,i]])idx[(a*n+b)*n+c]=h;}
 const get=(i,j,k)=>idx[(i*n+j)*n+k],first=b=>31-Math.clz32(b&-b);let eligible=0,labels=0,augmentable=0,vis=0,possible=0;let examples=[],surv=[];
 for(const row of indices){if(row<0||102*(row+1)>raw.length)throw Error("row");const b=new Uint8Array(816),links=new Uint32Array(n*n),deg=new Uint16Array(n);
  function toggle(j){let [a,c,d]=T[j];links[a*n+c]^=1<<d;links[c*n+a]^=1<<d;links[a*n+d]^=1<<c;links[d*n+a]^=1<<c;links[c*n+d]^=1<<a;links[d*n+c]^=1<<a;}
  function blockers(j){const [a,c,d]=T[j];return links[a*n+c]&links[c*n+d]&links[a*n+d];}
  for(let k=0;k<816;k++)if((raw[row*102+(k>>3)]>>(k&7))&1){b[k]=1;toggle(k);for(const x of T[k])deg[x]++;}
  const minima=Array.from(deg).filter(x=>x===79).length;if(minima>1)throw Error('out-of-range source');eligible++;
  for(let q=0;q<816;q++)if(!b[q]){const B=blockers(q);if(!B){if(requireSaturated)throw Error('input not saturated');continue;}
   if(B&(B-1))continue;const v=first(B);
   for(let m=0;m<3;m++){
    const h=T[q][m];const newMin=minima-(deg[h]===79?1:0)-(deg[v]===79?1:0)+(deg[v]===80?1:0);if(deg[v]<=79||newMin>1)continue;possible++;
    const p=get(v,T[q][(m+1)%3],T[q][(m+2)%3]);if(!b[p])throw Error("not blocked");
    toggle(p);toggle(q);b[p]=0;b[q]=1;let sat=true;
    for(let k=0;k<816;k++)if(!b[k]&&!blockers(k)){sat=false;break;}
    if(sat){labels++;surv.push([row,p,q]);if(examples.length<3)examples.push([row,p,q,v,h]);}else augmentable++;
    toggle(p);toggle(q);b[p]=1;b[q]=0;
   }
  }vis++;
 }
 return {source_count:indices.length,two_minimum_saturated_sources:eligible,distinct_labelled_switches_tested:possible,saturated_single_optimal_witnesses:labels,extendible_single_optimal_witnesses:augmentable,examples,surv};
}
function classifyNeighborMasks(raw,edits){
 const n=18,rows=[],ids=new Uint16Array(n*n*n),V=[...Array(n).keys()];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){let i=rows.length;rows.push([a,b,c]);for(const [u,v,w] of [[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]])ids[(u*n+v)*n+w]=i;}
 const idx=(a,b,c)=>ids[(a*n+b)*n+c],pack=v=>String.fromCharCode(...v),pc=z=>{z-=z>>>1&0x55555555;z=(z&0x33333333)+(z>>>2&0x33333333);return ((z+(z>>>4)&0xf0f0f0f)*0x1010101)>>>24;},bit=z=>31-Math.clz32(z&-z);
 const cells=new Map(),reps=[],maps=[],times={comparisons:0,backtracks:0};
 function newGraph(source,deleted,added){
  const base=raw.slice(102*source,102*(source+1));if(deleted>=0){if(!(base[deleted>>3]>>(deleted&7)&1)||(base[added>>3]>>(added&7)&1))throw Error('switch identity');
  base[deleted>>3]^=1<<(deleted&7);base[added>>3]^=1<<(added&7);}
  const neigh=new Uint32Array(n*n),deg=new Uint8Array(n),E=[];
  for(let i=0;i<rows.length;i++)if(base[i>>3]>>(i&7)&1){let [a,b,c]=rows[i];E.push(rows[i]);deg[a]++;deg[b]++;deg[c]++;neigh[a*n+b]|=1<<c;neigh[b*n+a]|=1<<c;neigh[a*n+c]|=1<<b;neigh[c*n+a]|=1<<b;neigh[b*n+c]|=1<<a;neigh[c*n+b]|=1<<a;}
  if(E.length!==484||Array.from(deg).filter(d=>d===79).length>1)throw Error('target size');
  let cc=Array.from(deg);const cmap=s=>{const lk=[...new Set(s)].sort();return [s.map(c=>lk.indexOf(c)),lk.length]};let [initial,k]=cmap(cc);cc=initial;
  for(;;){
   const z=V.map(u=>pack([cc[u],...V.filter(v=>v!==u).map(v=>cc[v]*20+pc(neigh[u*n+v])).sort((a,b)=>a-b)]));
   const [ny,h]=cmap(z);cc=ny;if(h>k&&h<n){k=h;continue;}k=h;if(k===n)break;
   const sig=V.map(()=>new Uint8Array(k*k));for(const [a,b,c] of E){const v=cc[a],w=cc[b],x=cc[c];sig[a][Math.min(w,x)*k+Math.max(w,x)]++;sig[b][Math.min(v,x)*k+Math.max(v,x)]++;sig[c][Math.min(v,w)*k+Math.max(v,w)]++;}
   const [nc,k2]=cmap(sig.map((s,u)=>String.fromCharCode(cc[u])+pack(s)));cc=nc;if(k2===k||k2===n){k=k2;break;}k=k2;
  }
  const pal=E.map(t=>{const [a,b,c]=t.map(i=>cc[i]).sort((u,v)=>u-v);return (a*18+b)*18+c;}).sort((u,v)=>u-v);
  const hist=V.map(v=>cc[v]*160+deg[v]).sort((a,b)=>a-b);
  return {neigh,cc,hash:pack(hist)+String.fromCharCode(65535)+pack(pal),base};
 }
 function iso(A,B){
  times.comparisons++;const cl=V.map(u=>V.filter(v=>A.cc[u]===B.cc[v]));if(cl.some(c=>!c.length))return null;
  const order=V.slice().sort((a,b)=>cl[a].length-cl[b].length),p=new Int8Array(n);p.fill(-1);
  function search(i,used){
   if(i===n)return true;const u=order[i];let dom=0;for(const v of cl[u])dom|=1<<v;dom&=~used;
   for(let j=0;dom&&j<i;j++){const x=order[j],px=p[x];let kk=dom;for(;kk;kk&=kk-1){let v=bit(kk);if(pc(A.neigh[u*n+x])!==pc(B.neigh[v*n+px]))dom&=~(1<<v);}
     for(let a=0;a<j;a++){let y=order[a],py=p[y],lk=B.neigh[px*n+py];dom&=A.neigh[x*n+y]&(1<<u)?lk:~lk;}}
   for(;dom;dom&=dom-1){const v=bit(dom);p[u]=v;if(search(i+1,used|(1<<v)))return true;times.backtracks++;}
   return false;
  }if(!search(0,0))return null;
  for(let i=0;i<rows.length;i++){const[a,b,c]=rows[i],j=idx(p[a],p[b],p[c]);if((A.base[i>>3]>>(i%8)&1)!==(B.base[j>>3]>>(j%8)&1))throw Error('bad permutation');}
  return Array.from(p);
 }
 for(let i=0;i<edits.length;i++){const [a,b,c]=edits[i],A=newGraph(a,b,c);let cs=cells.get(A.hash);if(!cs){cs=[];cells.set(A.hash,cs);}let key=-1,m=null;for(const id of cs){m=iso(A,reps[id].graph);if(m){key=id;break;}}
  if(key<0){key=reps.length;reps.push({graph:A,ref:i});cs.push(key);m=V.slice();}
  maps.push([key,i,m]);
 }
 return {stats:{labelled_witnesses:edits.length,isomorphism_classes:reps.length,coarse_invariant_groups:cells.size,...times},representative_source_edits:reps.map(r=>r.ref),maps};
}
function expandClosure(raw,begin,moves,classify){
 const count=raw.length/102,indices=Array.from({length:count-begin},(_,j)=>begin+j);const candidate=moves(raw,indices),edges=candidate.surv;
 const edits=Array.from({length:count},(_,j)=>[j,-1,-1]).concat(edges);const y=classify(raw,edits),newCount=y.representative_source_edits.length;
 for(let i=0;i<count;i++)if(y.representative_source_edits[i]!==i||y.maps[i][0]!==i)throw Error('old class was not stable');
 const next=new Uint8Array(102*newCount);next.set(raw);
 for(let i=count;i<newCount;i++){const [r,p,q]=edits[y.representative_source_edits[i]],h=raw.slice(102*r,102*r+102);h[p>>3]^=1<<(p%8);h[q>>3]^=1<<(q%8);next.set(h,102*i);}
 let arcs=new Uint8Array(edges.length*20),a=new DataView(arcs.buffer);
 for(let i=0;i<edges.length;i++){let [r,p,q]=edges[i],[id,j,pi]=y.maps[count+i];if(Math.max(r,id)>=65536||j!==count+i)throw Error('format');
 a.setUint16(20*i,r,true);a.setUint16(20*i+2,p,true);a.setUint16(20*i+4,q,true);a.setUint16(20*i+6,id,true);
 for(let v=0;v<18;v++){const k=5*v,z=i*20+8+(k>>3);arcs[z]|=(pi[v]<<(k%8))&255;if(k%8>3)arcs[z+1]|=pi[v]>>(8-k%8);}}
 const s={input_classes:count,expanded_from:begin,expanded_count:count-begin,eligible_switches:candidate.distinct_labelled_switches_tested,saturated_residual_arcs:edges.length,extendible_switches:candidate.extendible_single_optimal_witnesses,total_classes:newCount,new_classes:newCount-count,distinct_invariants:y.stats.coarse_invariant_groups,verified_permutations:edges.length,iso_backtracks:y.stats.backtracks};
 return {next,arcs,stats:s};
}
function residualFromExtendible(raw,marks){
 const n=18,ts=[],pos=new Uint16Array(n*n*n);for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){let z=ts.length;ts.push([a,b,c]);for(const[i,j,k]of[[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]])pos[(i*n+j)*n+k]=z;}
 const lookup=new Map(),sourceHandles=[],sourceRows=[],edits=[],origins=[],h={},resultCounts={candidate_marks:marks.length,swaps_tested:0,saturated_total:0,residual_saturated:0,again_extendible:0,known_repeated_saturated:0};
 for(const [row,e,q,w] of marks){
   const handle=row+':'+e;let src=lookup.get(handle);
   if(src===undefined){src=sourceRows.length;lookup.set(handle,src);const b=raw.slice(row*102,(row+1)*102);b[e>>3]^=1<<(e%8);sourceRows.push(b);sourceHandles.push([row,e]);}
   const b=sourceRows[src],u=ts[q];for(let m=0;m<3;m++){
    const p=pos[(w*n+u[(m+1)%3])*n+u[(m+2)%3]];if(!((b[p>>3]>>(p%8))&1)||((b[q>>3]>>(q%8))&1))throw Error('invalid switch');
    const D=b.slice();D[p>>3]^=1<<(p%8);D[q>>3]^=1<<(q%8);const A=new Uint32Array(n*n),ds=new Uint8Array(n);let size=0;
    for(let j=0;j<816;j++)if(D[j>>3]>>(j%8)&1){const [i,k,l]=ts[j];A[i*n+k]|=1<<l;A[k*n+i]|=1<<l;A[i*n+l]|=1<<k;A[l*n+i]|=1<<k;A[k*n+l]|=1<<i;A[l*n+k]|=1<<i;ds[i]++;ds[k]++;ds[l]++;size++;}
    if(size!==484||Math.min(...ds)<79)throw Error('invalid cardinality');let sat=true;for(let j=0;j<816;j++){const [i,k,l]=ts[j],x=A[i*n+k]&A[i*n+l]&A[k*n+l];
     if(D[j>>3]>>(j%8)&1){if(x)throw Error('tetrahedron');}else if(!x)sat=false;}
    resultCounts.swaps_tested++;if(!sat){resultCounts.again_extendible++;continue;}
    const minima=ds.reduce((a,x)=>a+(x===79),0);resultCounts.saturated_total++;h[minima]=(h[minima]||0)+1;
    if(minima>=2){resultCounts.known_repeated_saturated++;continue;}
    resultCounts.residual_saturated++;edits.push([src,p,q]);origins.push([row,e,p,q]);
   }
 }
 const sources=new Uint8Array(102*sourceRows.length);sourceRows.forEach((b,i)=>sources.set(b,102*i));
 return {stats:{...resultCounts,distinct_source_labels:sourceRows.length,by_optimal_deletions:h},sourceHandles,sources,edits,origins};
}
const sha=b=>createHash('sha256').update(b).digest('hex');
function close(raw,begin,base){for(let depth=0;depth<30;depth++){const t=expandClosure(raw,begin,saturatedNeighbors,classifyNeighborMasks);fs.writeFileSync(base+'-'+depth+'.arcs',t.arcs);console.log(JSON.stringify({base,depth,...t.stats,arcs_sha256:sha(t.arcs),roster_sha256:sha(t.next)}));begin=raw.length/102;raw=t.next;if(!t.stats.new_classes)return raw;}throw Error('closure incomplete');}
const seed=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));const f1=Buffer.from(seed.files['tier1.roster'].base64,'base64'),f0=Buffer.from(seed.files['tier0.roster'].base64,'base64');const initial=new Uint8Array(Buffer.concat([f1,f0]));if(sha(initial)!=='87dfe529b1ba5d430b85f6c9ba63f19dba7e872e60f8e89c939c11e1ea31a4d5')throw Error('seeds');const A=close(initial,0,'repeated');const src=new Uint8Array(gunzipSync(fs.readFileSync(process.argv[3])));if(sha(src)!=='c8d03e2005eed1fcc5617f7c6305da317696f1e072eac743dc8cdcba59426257')throw Error('parents');const marks=JSON.parse(fs.readFileSync(process.argv[4],'utf8'));
const boundary=residualFromExtendible(src,marks);const first=A.length/102,input=new Uint8Array(A.length+boundary.sources.length);input.set(A);input.set(boundary.sources,A.length);const edits=Array.from({length:first},(_,i)=>[i,-1,-1]).concat(boundary.edits.map(([i,p,q])=>[first+i,p,q]));const matches=classifyNeighborMasks(input,edits);const mixed=new Uint8Array(102*matches.representative_source_edits.length);for(let i=0;i<mixed.length/102;i++){const [r,p,q]=edits[matches.representative_source_edits[i]],m=input.slice(102*r,102*(r+1));if(p>=0){m[p>>3]^=1<<(p&7);m[q>>3]^=1<<(q&7);}mixed.set(m,i*102);}
const B=new Uint8Array(22*boundary.origins.length),dv=new DataView(B.buffer);for(let i=0;i<boundary.origins.length;i++){const[id,j,pi]=matches.maps[first+i];if(j!==first+i)throw Error('offset');[...boundary.origins[i],id].forEach((a,k)=>dv.setUint16(i*22+2*k,a,true));for(let v=0;v<18;v++){const k=v*5,h=i*22+10+(k>>3);B[h]|=(pi[v]<<(k&7))&255;if((k&7)>3)B[h+1]|=pi[v]>>(8-(k&7));}}
fs.writeFileSync('extendible-boundary.arcs',B);console.log(JSON.stringify({boundary:boundary.stats,combined:matches.stats,boundary_sha256:sha(B)}));const final=close(mixed,first,'global');fs.writeFileSync('residual18.bin',final);console.log(JSON.stringify({residual:final.length/102,raw_sha256:sha(final)}));
