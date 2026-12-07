import {endpointMinimum} from './audit-sharp-prices.mjs';
const dot=(a,b)=>a.reduce((s,x,k)=>s+x*b[k],0);
export function pentagonParts(v,nb) {
 const mask=v.reduce((m,x,k)=>m|((x>0)<<k),0), groups=new Map();
 for(let k=0;k<v.length;k++)if(v[k]){const key=nb[k]&mask;if(!groups.has(key))groups.set(key,[]);groups.get(key).push(k);}
 const parts=[...groups.values()];
 if(parts.length!==5)return null;
 const masses=parts.map(g=>g.reduce((s,i)=>s+v[i],0));
 if(!masses.every(m=>m===masses[0]))return null;
 const joined=(g,h)=>((nb[g[0]]>>h[0])&1);
 if(parts.some(g=>joined(g,g)||parts.filter(h=>joined(g,h)).length!==2))return null;
 if(parts.some(g=>parts.some(h=>g.some(i=>h.some(j=>((nb[i]>>j)&1)!==joined(g,h))))))return null;
 return parts;
}

export function weightedPentagonMenu(vertices,nb,owner) {
 const items=[];
 for(let i=0;i<vertices.length;i++){
  const v=vertices[i],parts=pentagonParts(v,nb);if(!parts)continue;
  const result=endpointMinimum(v,nb),S=v.reduce((s,x)=>s+x);
  if(result.best*50!==result.den)throw Error('balanced pentagon minimum');
  const options=[], two=new Map();
  for(const [full,pivot,r] of result.minimizers){
   const y=v.map(()=>0);result.sites.forEach((a,k)=>{y[a]=(full>>k)&1?2*v[a]:k===pivot?r:0;});
   if(v.some((x,k)=>(owner>>k&1)&&y[k]!==2*x))continue;
   const open=parts.map((g,j)=>g.some(k=>!(owner>>k&1)&&y[k]>0)?j:-1).filter(j=>j>=0);
   if(open.length!==1)throw Error('owner-saturating extra class');
   if(!two.has(open[0]))two.set(open[0],[]);
   two.get(open[0]).push(options.length);
   options.push({y,d:nb.map(m=>y.reduce((s,x,k)=>s+x*((m>>k)&1),0))});
  }
  if(two.size!==2)throw Error('owner does not see two residual classes');
  const [first,last]=[...two.values()];
  const pairs=[];for(const a of first)for(const b of last)pairs.push([a,b],[b,a]);
  items.push({i,v,S,parts,options,pairs});
 }
 const cost=(a,b,x,y)=>dot(a.options[x].d,b.options[y].y);
 const allowed=items.map((a,i)=>items.map((b,j)=>{
  if(i===j)return null;
  return a.pairs.map(x=>b.pairs.map(y=>25*(cost(a,b,x[0],y[0])+cost(a,b,x[1],y[1]))<=8*a.S*b.S));
 }));
 let states=0;
 function search(dom){
  states++;
  for(let changed=true;changed;){
   changed=false;
   for(let i=0;i<items.length;i++)for(let j=0;j<items.length;j++)if(i!==j){
    const keep=dom[i].filter(x=>dom[j].some(y=>allowed[i][j][x][y]));
    if(!keep.length)return null;
    if(keep.length<dom[i].length){changed=true;dom[i]=keep;}
   }
  }
  const choose=dom.map((a,i)=>[a.length,i]).filter(([n])=>n>1).sort((a,b)=>a[0]-b[0])[0];
  if(!choose)return dom.map(a=>a[0]);
  const i=choose[1];for(const x of dom[i]){const next=dom.map(a=>a.slice());next[i]=[x];const result=search(next);if(result)return result;}return null;
 }
 const dom=items.map(a=>a.pairs.map((_,k)=>k));
 if(dom.length)dom[0]=dom[0].filter(k=>k%2===0);
 const hit=search(dom);if(!hit)return {ok:false,states,sharp_points:items.length};
 const labelsByVector={},margins=[];
 for(let i=0;i<items.length;i++){
  const a=items[i],x=a.pairs[hit[i]];labelsByVector[a.v.join(',')]=x.map(k=>a.options[k].y);
  for(let j=0;j<=i;j++){const b=items[j],y=b.pairs[hit[j]];
   const gap=8*a.S*b.S-25*(cost(a,b,x[0],y[0])+cost(a,b,x[1],y[1]));if(gap<0)throw Error('false coupled pair');margins.push(gap);}
 }
 return {ok:true,states,sharp_points:items.length,checked_pairs:margins.length,tight_pairs:margins.filter(x=>x===0).length,labelsByVector};
}
