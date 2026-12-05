// Rebuild precisely the signed table IDs still reserved on each support.
// The global integer encodes ternary coordinates with coordinate zero least significant.
export function rebuildScopedNativeTables(g,catalogue,domain) {
 const {N,add,sub,opp,rep}=g,point=(i,p)=>3*catalogue.rows[i].reduce((v,a)=>3*v+a,0)+(catalogue.phases[i]+p)%3;
 const occupied=new Set([1]),bases=catalogue.specification.map(([i,j,k])=>{
   const a=point(i,0),b=point(j,0),c=point(k,1),t=add(a,add(b,c));
   const axes=[rep[sub(b,a)],rep[sub(c,a)],rep[sub(c,b)]],hole=rep[t];
   for(const x of [...axes,hole]){if(occupied.has(x))throw Error('overlap in native bases');occupied.add(x);}return {axes,hole,t};
 });
 return domain.map(([s,n,encoded])=>{
    const allowed=Uint8Array.fromBase64(encoded),{axes,hole,t}=bases[s],pg=[...axes,hole],U=[0,...pg,...pg.map(x=>opp[x])],seen=new Uint8Array(N),templates=[];
    for(const x of U)seen[x]=1;
    for(let x=1;x<N;x++)if(!seen[x]){
      const outer=[];for(const u of U){const v=add(x,u);seen[v]=seen[opp[v]]=1;outer.push(rep[v]);}
      if(outer.some(x=>occupied.has(x)))continue;
      for(const v of axes)for(const a of outer)templates.push([v,a,outer]);
    }
    templates.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);const found=[];
    for(let b=0;b<4*templates.length;b++)if(allowed[b>>3]&(1<<(b&7))){
      const[v,a,outer]=templates[b>>2],u=[hole,rep[add(hole,a)],rep[sub(hole,a)]],w=[a,rep[add(a,v)],rep[sub(a,v)]],used=new Set([...axes,...u,...w]),short=outer.filter(x=>!used.has(x));
      const cells=[...axes.map(x=>[x,t]),...u.map(x=>[x,b&2?opp[a]:a]),...w.map(x=>[x,b&1?opp[v]:v]),...short.map(x=>[x,0])].sort((a,b)=>a[0]-b[0]);
      if(short.length!==4||cells.length!==13)throw Error('wrong local model');found.push({support:s,id:b+1,space:cells.map(x=>x[0]),short,cells});
    }
    if(found.length!==n)throw Error('signed domain count differs at support '+s);return found;
 });
}
