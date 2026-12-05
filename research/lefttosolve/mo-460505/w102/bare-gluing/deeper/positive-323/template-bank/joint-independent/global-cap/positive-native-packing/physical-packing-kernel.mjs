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
