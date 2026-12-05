// Construct a physical 28-point plane certificate from a chosen real line.
export function growNativePencilWitness(g,D0,physical,hosts,d,starts) {
 const N=g.n,D=new Int16Array(D0);for(const H of hosts)for(const[a,t]of H.cells){if(D[a]>=0&&D[a]!==t)throw Error('incompatible assumed tables');D[a]=D[g.opp[a]]=t;}
 if(D[d]<0)throw Error('test pencil lacks a specified line');
 const L=[0,d,g.sub(D[d],d)],line=new Set(L),donors=[],post=Array.from({length:N},()=>[]);
 function donor(kind,idx,shift,points){
   const anchor=points.filter(p=>line.has(p));if(anchor.length<2)return;
   const others=points.filter(p=>!line.has(p));if(!others.length)return;
   const i=donors.length;donors.push({kind,idx,shift,anchor:anchor.slice(0,2),others});for(const z of others)post[z].push(i);
 }
 for(let f=0;f<physical.length/N;f++){
   const inside=[],has=new Set;for(let x=0;x<N;x++)if(physical[N*f+x]===1){inside.push(x);has.add(x);}
   const done=new Set;
   for(const a of inside)for(let j=0;j<L.length;j++){
     const w=g.sub(L[j],a);if(done.has(w))continue;
     if(!L.some((p,i)=>i!==j&&has.has(g.sub(p,w))))continue;
     done.add(w);donor('fragment',f,w,inside.map(x=>g.add(x,w)));
   }
 }
 for(let i=0;i<hosts.length;i++){const H=hosts[i];donor('vector',i,0,[0,...H.space,...H.space.map(v=>g.opp[v])]);}
 for(const seed of starts){if(line.has(seed))continue;
   const list=[...L,seed],inHull=new Set(list),used=new Set,operations=[];
   for(let j=0;j<list.length&&list.length<28;j++){
     const x=list[j];for(let k=0;k<j&&list.length<28;k++){
       const y=list[k],t=D[g.sub(x,y)];if(t<0)continue;
       const z=g.sub(t,g.add(x,y));if(inHull.has(z))continue;
       inHull.add(z);list.push(z);operations.push(['join',x,y,z]);
     }
     for(const i of post[x]){if(used.has(i)||list.length>=28)continue;used.add(i);
       const a=donors[i],news=[];
       for(const y of a.others)if(!inHull.has(y)&&list.length<28){list.push(y);inHull.add(y);news.push(y);}
       if(news.length)operations.push([a.kind,a.idx,a.shift,a.anchor,x,news]);
     }
   }
   if(list.length===28)return {line:L,total:D[d],off_line_seed:seed,operations,points:list};
 }
 return null;
}
