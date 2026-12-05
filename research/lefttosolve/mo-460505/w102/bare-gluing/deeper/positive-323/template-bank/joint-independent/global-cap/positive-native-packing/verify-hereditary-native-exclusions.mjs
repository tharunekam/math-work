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
