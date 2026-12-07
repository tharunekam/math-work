import fs from 'node:fs';
import crypto from 'node:crypto';
function canonicalHoles(edges) {
 const n=9,adj=Array.from({length:n},()=>Array(n).fill(0));for(let [i,j] of edges)adj[i][j]=adj[j][i]=1;
 let labels=adj.map(a=>a.reduce((x,y)=>x+y,0));
 for(let round=0;round<n;round++){
  const sig=labels.map((c,i)=>`${c}/${labels.filter((_,j)=>adj[i][j]).sort((a,b)=>a-b).join(',')}`),distinct=[...new Set(sig)].sort();
  const next=sig.map(s=>distinct.indexOf(s)),stop=new Set(labels).size===distinct.length;labels=next;if(stop)break;
 }
 const groups=[];for(let i=0;i<n;i++)(groups[labels[i]]??=[]).push(i);
 let best=Number.MAX_SAFE_INTEGER,bestMap=null,order=[];function visit(k){if(k===groups.length){let code=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)code=2*code+adj[order[i]][order[j]];if(code<best){best=code;bestMap=[...order];}return;}
 const g=groups[k];if(g.every(i=>adj[i].every(v=>!v))){order.push(...g);visit(k+1);order.length-=g.length;return;}
 function rec(ix){if(ix===g.length){visit(k+1);return;}let seen=new Set;for(let t=ix;t<g.length;t++){let twin=adj[g[t]].join('');if(seen.has(twin))continue;seen.add(twin);[g[ix],g[t]]=[g[t],g[ix]];order.push(g[ix]);rec(ix+1);order.pop();[g[ix],g[t]]=[g[t],g[ix]];}}rec(0);
 }visit(0);return {canonical:best,map:bestMap};
}

function allHoleShapes(canonical){
 const layers=[[{edge:[],k:0}]];
 const pos=(i,j)=>i*(17-i)/2+j-i-1;for(let k=1;k<=6;k++){let seen=new Map;
  for(let g of layers[k-1]){let old=new Set(g.edge.map(e=>pos(...e)));for(let i=0;i<9;i++)for(let j=i+1;j<9;j++){if(old.has(pos(i,j)))continue;let edge=[...g.edge,[i,j]],z=canonical(edge);if(!seen.has(z.canonical))seen.set(z.canonical,{edge,k,canonical:z.canonical});}}layers.push([...seen.values()].sort((a,b)=>a.canonical-b.canonical));}
 return layers;
}

function atlasTransitions(canonicalHoles,allHoleShapes) {
 const levels=allHoleShapes(canonicalHoles), types=levels.flat(), pairs=[];
 for(let a=0;a<9;a++)for(let b=a+1;b<9;b++)pairs.push([a,b]);
 function graphWord(edges){let mask=0;for(const [i,j] of pairs)mask=2*mask+Number(edges.some(([a,b])=>(a===i&&b===j)||(a===j&&b===i)));return mask;}
 function unpack(m,i,j){if(i===j)return 0;if(j<i)[i,j]=[j,i];const pos=i*(17-i)/2+j-i-1;return Math.floor(m/2**(35-pos))%2;}
 const rep=types.map((t,id)=>({id,k:t.k,edges:t.edge,mask:graphWord(t.edge),canon:canonicalHoles(t.edge)}));
 const index=new Map(rep.map(t=>[t.canon.canonical,t]));
 const transfers=[];
 for(const init of rep.filter(t=>t.k<6)){
   const rows=[];
   for(const [u,v] of pairs){
     const already=unpack(init.mask,u,v);
     const ext=already?init.edges:[...init.edges,[u,v]];
     const result=canonicalHoles(ext);
     const target=index.get(result.canonical);
     if(!target||target.k>init.k+1)throw Error('invalid representative');
     const sites=Array(9);result.map.forEach((site,k)=>{sites[site]=target.canon.map[k];});
     if(new Set(sites).size!==9)throw Error('transition lost a vertex');
     for(let x=0;x<9;x++)for(let y=0;y<9;y++){
       const h=unpack(init.mask,x,y) || (x===u&&y===v) || (x===v&&y===u);
       if(Boolean(h)!==Boolean(unpack(target.mask,sites[x],sites[y])))throw Error('invalid graph isomorphism');
     }
     const chart=sites.reduce((acc,x,i)=>acc+x*9**i,0);
     rows.push([target.id,chart]);
   }
   transfers.push(rows);
 }
 return {layers:levels.map(l=>l.length), masks:rep.map(r=>r.mask),depths:rep.map(r=>r.k),transfers};
}
const data=JSON.stringify(atlasTransitions(canonicalHoles,allHoleShapes))+'\n';
const sha=crypto.createHash('sha256').update(data).digest('hex');
if(sha!=='5e0f5295bda9ec979290e2bd036a987baf49ad53ef5f8a42ad1f17562bcd48bb')throw Error('graph atlas changed');
fs.writeFileSync(process.argv[2],data);
console.log(sha);
