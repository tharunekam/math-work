function bits(x) { let r=0; while(x){x&=x-1;r++;} return r; }
function words(h,t) {
  return Array.from({length:2**h},(_,w)=>w).filter(w=>bits(w)===t);
}
function solveLayer(h,t) {
  const all=words(h,t), n=all.length;
  if(t===0||t===h)return {weight:t,maximum:1,code:all,nodes:1};
  const shadowBound=Math.min(Math.floor(words(h,t-1).length/t),
    Math.floor(words(h,t+1).length/(h-t)));
  const adjacent=all.map(x=>all.map(y=>bits(x^y)>=4));
  let best=[], nodes=0;
  function search(curr,roster) {
    nodes++;
    if(curr.length>best.length)best=curr.slice();
    if(best.length===shadowBound||curr.length+roster.length<=best.length)return;
    // Partition by incompatible classes. A code can select at most one member of each class.
    const sorted=[],colors=[]; let left=roster.slice(), color=0;
    while(left.length) {
      color++; const group=[], rest=[];
      for(const i of left) {
        if(group.every(j=>!adjacent[i][j])){group.push(i);sorted.push(i);colors.push(color);}
        else rest.push(i);
      }
      left=rest;
    }
    for(let i=sorted.length-1;i>=0;i--){
      if(best.length===shadowBound||curr.length+colors[i]<=best.length)return;
      const v=sorted[i], next=sorted.slice(0,i).filter(u=>adjacent[u][v]);
      search([...curr,v],next);
    }
  }
  search([],all.map((_,i)=>i));
  const code=best.map(i=>all[i]).sort((a,b)=>a-b);
  if(code.some((x,i)=>bits(x)!==t||code.slice(i+1).some(y=>bits(x^y)<4)))throw Error('infeasible code');
  return {weight:t,maximum:code.length,code,nodes};
}
function certificate() {
  const out=[];
  for(let h=2;h<=8;h++){const layers=[];for(let t=0;t<=h;t++)layers.push(solveLayer(h,t));
    out.push({h,layers,allLayers:layers.reduce((s,a)=>s+a.maximum,0)});
  }
  return out;
}

const fs=require('node:fs'), path=require('node:path');
const expected=JSON.parse(fs.readFileSync(path.join(__dirname,'heavy-atom-code-layers.json'),'utf8'));
const result=certificate();
if(JSON.stringify(result)!==JSON.stringify(expected))throw Error('code layer receipt mismatch');
for(const row of result)console.log(row.h,row.layers.map(v=>v.maximum).join(','),row.allLayers);
