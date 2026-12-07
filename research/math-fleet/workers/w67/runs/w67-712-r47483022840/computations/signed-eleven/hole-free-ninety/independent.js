function independentNine(ordinary,h){
 const pop=x=>{let k=0;while(x){x&=x-1;k++;}return k;};
 const T=Array.from({length:512},(_,i)=>i).filter(i=>pop(i)===3),old=new Set(ordinary);
 const domain=Array.from({length:9},(_,i)=>Array.from({length:512},(_,m)=>m).filter(m=>!(m>>i&1)&&ordinary.every(t=>!(t>>i&1)||((t&~(1<<i))&m)!==(t&~(1<<i)))).map(m=>[m,pop(m)*(pop(m)-1)/2]).sort((a,b)=>b[1]-a[1]));
 const order=Array.from({length:9},(_,i)=>i).sort((a,b)=>domain[a].length-domain[b].length||b-a);
 const rows=Array(9).fill(0),result=[];let nodes=0,target=84-ordinary.length-h,orientations=0;
 function visit(k,total){
  nodes++;if(total>target)return;
  const f=[];let ceiling=0;
  for(let o=k;o<9;o++){const i=order[o];let forbidden=0;for(let p=0;p<k;p++)if(rows[order[p]]>>i&1)forbidden|=1<<order[p];f.push(forbidden);ceiling+=domain[i].find(([m])=>!(m&forbidden))[1];}
  if(total+ceiling<target)return;
  if(k===9){
   if(total!==target)return;
   orientations++;
   const holes=T.filter(t=>!old.has(t)&&!order.some(i=>(t>>i&1)&&((t^(1<<i))&rows[i])===(t^(1<<i))));
   if(holes.length!==h)throw Error("fork/ordinary partition");
   const D=order.slice().sort((a,b)=>a-b).map(i=>ordinary.filter(t=>t>>i&1).length-2*holes.filter(t=>t>>i&1).length);
   result.push({rows:rows.slice(),D,holes});
   return;
  }
  const i=order[k];for(const [m,F]of domain[i])if(!(m&f[0])){rows[i]=m;visit(k+1,total+F);}
 }
 visit(0,0);return {result,nodes,orientations};
}
function replayIncident(n,ordinary,rows,childE,extraH,onReach){
 const node=(1<<n),mask=node-1,size=Array(node).fill(0);for(let v=1;v<node;v++)size[v]=1+size[v&(v-1)];
 const pair=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pair.push([i,j,(1<<i)|(1<<j)]);
 const word=new Map(pair.map((p,i)=>[p[2],i]));const triangles=ordinary.map(t=>Array.from(word.keys()).filter(p=>(t&p)===p).map(p=>word.get(p)));
 const d=rows.map(r=>size[r]),required=pair.length-(childE-ordinary.length)-extraH;
 let trials=0,forkChoices=0,repairs=0,admitted=0;
 function rec(v,out,inc,spokes){if(v<n){rec(v+1,out,inc,spokes);rec(v+1,out|1<<v,inc,spokes);rec(v+1,out,inc|1<<v,spokes+d[v]);return;}trials++;
  if(size[out]*(size[out]-1)/2+spokes!==required)return;forkChoices++;
  const possible=pair.map(([i,j,p])=>(p&out)!==p&&!(inc>>i&1&&rows[i]>>j&1)&&!(inc>>j&1&&rows[j]>>i&1));
  let can=extraH?pair.flatMap((_,k)=>possible[k]?[k]:[]):[-1];
  for(const t of triangles){if(t.every(p=>possible[p])){can=can.filter(p=>t.includes(p));if(!can.length)break;}}
  for(const omit of can){repairs++;const nextOrd=ordinary.concat(pair.flatMap(([i,j,p],k)=>possible[k]&&k!==omit?[node|p]:[]));
   if(nextOrd.length!==childE)throw Error("local size");
   admitted++;const nextRows=rows.map((r,i)=>r|((inc>>i&1)?node:0)).concat(out);onReach(nextOrd,nextRows,omit<0?0:node|pair[omit][2]);
  }
 }rec(0,0,0,0);return {trials,forkChoices,repairs,admitted};
}function main(e47,e48){const front=[],s={nodes:0,directions:0,trials:0,forkChoices:0};
 for(const ordinary of e47.concat(e48)){const r=independentNine(ordinary,0);s.nodes+=r.nodes;s.directions+=r.orientations;for(const w of r.result){const v=replayIncident(9,ordinary,w.rows,66,0,(o,rows)=>front.push({o,rows}));s.trials+=v.trials;s.forkChoices+=v.forkChoices;}}
 const terminal=[];for(const [e,h]of [[90,0],[92,1]]){const t={trials:0,forkChoices:0,repairs:0,admitted:0};for(const w of front){const r=replayIncident(10,w.o,w.rows,e,h,()=>{});for(const k of Object.keys(t))t[k]+=r[k];}if(t.admitted)throw Error("unexcluded wire");terminal.push({e,h,...t});}
 return {parent:s,frontier:front.length,terminal};
}
const fs=require("node:fs"),path=require("node:path");const get=name=>JSON.parse(fs.readFileSync(path.join(__dirname,name),"utf8"));console.log(JSON.stringify(main(get("E47-H0.json"),get("E48-H0.json")),null,2));
