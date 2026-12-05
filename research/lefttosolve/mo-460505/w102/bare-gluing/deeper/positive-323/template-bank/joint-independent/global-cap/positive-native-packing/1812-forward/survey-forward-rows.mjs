export function explainNativeGeometry(g,previous,candidate,nonshort) {
 for(const H of previous){const overlap=H.space.filter(d=>candidate.space.includes(d));if(overlap.length>1)return {kind:'two mandatory vector hosts share a projective line',host:[H.support,H.id],overlap};
   if(overlap.some(d=>!H.short.includes(d)||!candidate.short.includes(d)))return{kind:'vector hosts share a nonshort point',host:[H.support,H.id],overlap};}
 const all=[...previous,candidate],short=new Set([1,...all.flatMap(m=>m.short)]);
 for(const[a,b]of[[38,85],[119,1310],[314,1260],[423,460],[870,884]])if(short.has(a)||short.has(b)){short.add(a);short.add(b);}
 for(const a of short)if(nonshort.has(a))return{kind:'required short is forbidden',axis:a};
 for(const H of all)for(const[d,t]of H.cells)if(t&&short.has(d))return{kind:'required short already has a nonzero sum',axis:d,total:t,host:[H.support,H.id]};
 const list=[...short];for(let i=1;i<list.length;i++)for(let j=0;j<i;j++)for(const z of[g.rep[g.add(list[i],list[j])],g.rep[g.sub(list[i],list[j])]])if(short.has(z))return{kind:'three required shorts are collinear',axes:[list[i],list[j],z]};
 return null;
}
export function previousMandatoryOverflow(g,fragments) {
 const seen=new Uint32Array(g.N),Q=new Uint16Array(28);
 for(let f=0;f<fragments.length;f++){const points=fragments[f].P;let n=points.length;
   for(let j=0;j<n;j++){Q[j]=points[j];seen[Q[j]]=f+1;}
   const ops=[];
   for(let j=1;j<n&&n<28;j++)for(let i=0;i<j&&n<28;i++){const a=Q[i],b=Q[j],t=g.D[g.sub(a,b)];if(t<0)continue;const x=g.sub(t,g.add(a,b));if(seen[x]===f+1)continue;seen[x]=f+1;Q[n++]=x;ops.push([a,b,x]);}
   if(n===28)return {kind:'28 from a parent mandatory fragment',index:f,initial:points,joins:ops};
 }
 return null;
}

// Necessary physical screens for constructive partial native packings.
export function attachPackingGeometry(g,fixed,row,forbiddenShort) {
 const proposed=fixed.concat([row]),Q=new Set([1]),pairs=[[38,85],[119,1310],[314,1260],[423,460],[870,884]];
 for(const H of proposed)for(const p of H.short)Q.add(p);
 for(const[a,b]of pairs)if(Q.has(a)||Q.has(b)){Q.add(a);Q.add(b);}
 if(Q.size>112||[...Q].some(p=>forbiddenShort.has(p)))return null;
 for(const H of proposed)for(const[d,t]of H.cells)if(t&&Q.has(d))return null;
 for(const H of fixed){const common=H.space.filter(q=>row.space.includes(q));if(common.length>1||common.some(q=>!H.short.includes(q)||!row.short.includes(q)))return null;}
 const S=[...Q];for(let i=1;i<S.length;i++)for(let j=0;j<i;j++)if(Q.has(g.rep[g.add(S[i],S[j])])||Q.has(g.rep[g.sub(S[i],S[j])]))return null;
 const D=new Int16Array(g.D);for(const[d,t]of row.cells){if(D[d]>=0&&D[d]!==t)return null;D[d]=D[g.opp[d]]=t;}
 return {geometry:{...g,D,hosts:proposed},forced_shorts:S.sort((a,b)=>a-b)};
}
export function fastPreviousFragmentOverflow(g,fragments) {
 const mark=new Int32Array(g.N),P=new Uint16Array(28);let serial=0;
 for(const B of fragments){if(B.P.length>27)throw Error('inconsistent ancestor');serial++;
  let n=B.P.length;for(let i=0;i<n;i++){P[i]=B.P[i];mark[P[i]]=serial;}
  for(let j=1;j<n&&n<28;j++)for(let i=0;i<j&&n<28;i++){
   const a=P[i],b=P[j],t=g.D[g.sub(a,b)];if(t<0)continue;const z=g.sub(t,g.add(a,b));if(mark[z]===serial)continue;mark[z]=serial;P[n++]=z;
  }if(n===28)return {source:B.source,base_points:B.P,overflow:Array.from(P)};
 }
 return null;
}
export function checkFixedVectorCosets(g,fragments) {
 let checks=0,nontrivial=0;
 for(const H of g.hosts){
   const pts=[0,...H.space,...H.space.map(x=>g.opp[x])],c=new Int16Array(g.N).fill(-1);let n=0;
   for(let x=0;x<g.N;x++)if(c[x]<0){for(const v of pts)c[g.add(x,v)]=n;n++;}
   if(n!==81)throw Error('bad 27-point host');
   const last=new Int32Array(81).fill(-1),counts=new Uint8Array(81),a=new Uint16Array(81),b=new Uint16Array(81);
   for(let f=0;f<fragments.length;f++){
     const P=fragments[f].P;checks++;const top=c[P[0]];if(P.every(v=>c[v]===top))continue;
     for(const p of P){const u=c[p];if(last[u]!==f){last[u]=f;counts[u]=1;a[u]=p;}else if(++counts[u]===2){b[u]=p;}else{
      nontrivial++;if(counts[u]>3||g.D[g.sub(a[u],b[u])]!==g.add(a[u],g.add(b[u],p)))return {conflict:{kind:'distinct planes with a noncollinear coset intersection',host:[H.support,H.id],source:f,representatives:[a[u],b[u],p]},checks,nontrivial};
     }}
   }
 }
 return {checks,nontrivial};
}

export function exhaustClosedTriangles(g, limit=1) {
 const {N,D,add,sub,rep}=g,known=[];for(let d=1;d<N;d++)if(rep[d]===d&&D[d]>=0)known.push(d);
 const touched=new Set(g.hosts.at(-1).cells.map(a=>a[0]));known.sort((a,b)=>(touched.has(b)-touched.has(a))||a-b);
 const seen=new Int32Array(N),lits=new Int16Array(28),witnesses=[];let serial=0,examined=0;
 for(const d of known)for(let b=1;b<N;b++){if(d===b||D[d]===add(d,b))continue;
   serial++;examined++;lits[0]=0;lits[1]=d;lits[2]=b;seen[0]=seen[d]=seen[b]=serial;
   let n=3,closed=true;const parents=[];
   for(let j=1;j<n&&n<28;j++)for(let i=0;i<j&&n<28;i++){
     const p=lits[i],q=lits[j],t=D[sub(p,q)];if(t<0){closed=false;continue;}
     const z=sub(t,add(p,q));if(seen[z]===serial)continue;
     seen[z]=serial;lits[n++]=z;parents.push([p,q,z]);
   }
   if(n===28||closed&&n<27){
     witnesses.push({noncollinear_seed:[0,d,b],signed_seed_check:[d,D[d],add(d,b)],reason:n===28?'28-point plane':'closed proper noncollinear subset',points:Array.from(lits.slice(0,n)),parents});
     if(witnesses.length>=limit)return {examined,witnesses,exhausted:false};
   }
 }
 return {examined,witnesses,exhausted:true};
}

export function surveyCompulsoryThirdRows(g,rows,parent,nonshort,range,knownDead) {
 const results=[];
 for(let k=range[0];k<Math.min(range[1],rows.length);k++){
  const h=rows[k];if(knownDead.has(h.id)){results.push({id:h.id,prior:knownDead.get(h.id)});continue;}
  const geo=explainNativeGeometry(g,g.hosts,h,nonshort);
  if(geo){results.push({id:h.id,geometry:geo});continue;}
  const a=attachPackingGeometry(g,g.hosts,h,nonshort);if(!a)throw Error('two geometry checks disagree for '+h.id);
  const overflow=previousMandatoryOverflow(a.geometry,parent);
  if(overflow){results.push({id:h.id,parent_overflow:overflow});continue;}
  const tr=exhaustClosedTriangles(a.geometry);
  if(tr.witnesses.length){results.push({id:h.id,triangle:tr.witnesses[0]});continue;}
  const cc=checkFixedVectorCosets(a.geometry,parent);
  if(cc.conflict){results.push({id:h.id,coset:cc.conflict});continue;}
  results.push({id:h.id,survived:true,triangles:tr.examined,fragment_cosets:cc.checks});
 }
 return results;
}
