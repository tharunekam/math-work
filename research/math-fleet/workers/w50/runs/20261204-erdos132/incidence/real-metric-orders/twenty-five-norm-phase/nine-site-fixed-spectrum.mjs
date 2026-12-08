import { catalogue, I } from "./matched-small-fixed-spectra.mjs";

function latticePalettes() {
  const nodes=[[0,0],[1,0]];
  const norm=(x,y)=>x*x+x*y+y*y;
  for(let a=-10;a<=10;a++) for(let b=-10;b<=10;b++) {
    const p=norm(a,b),q=norm(a-1,b);
    if(p>0&&q>0&&p<=64&&q<=64) nodes.push([a,b]);
  }
  const dist=nodes.map(([x,y])=>nodes.map(([u,v])=>norm(x-u,y-v)));
  const results=new Map(), chosen=[0,1], colors=new Uint8Array(65);
  colors[1]=1;
  let visits=0;
  function visit(start,nColors) {
    if(chosen.length===9) {
      const key=Array.from({length:64},(_,i)=>i+1).filter(c=>colors[c]).join(",");
      if(!results.has(key)) results.set(key,{count:0,sample:chosen.map(i=>nodes[i])});
      results.get(key).count++;
      return;
    }
    for(let i=start;i<nodes.length;i++) {
      let add=[];
      for(const j of chosen) {
        const d=dist[i][j];
        if(d>64) {add=null;break;}
        if(!colors[d]&&!add.includes(d)) add.push(d);
        if(nColors+add.length>4) {add=null;break;}
      }
      if(!add) continue;
      for(const d of add) colors[d]=1;
      chosen.push(i);visits++;visit(i+1,nColors+add.length);chosen.pop();
      for(const d of add) colors[d]=0;
    }
  }
  visit(2,1);
  return {nodes:nodes.length,visits,palettes:[...results]};
}
const lattice=latticePalettes();
if (lattice.palettes.length!==1 || lattice.palettes[0][0]!=="1,3,4,7") throw Error("unexpected lattice palette");
const rows=catalogue([1,3,4,7].map(I));
console.log(JSON.stringify({lattice,rows},null,2));