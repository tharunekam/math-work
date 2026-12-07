import fs from 'node:fs';
function joinAllFiveFaces(seed,maxOutside){
  const edge=(i,j)=>j*(j-1)/2+i;
  const id=s=>s.join(",");
  const result={};
  function sublists(n,k){
    const levels=[];
    function pick(i,s){if(s.length===k){levels.push(s);return;}
      for(let x=i;x<=n-(k-s.length);x++)pick(x+1,s.concat(x));}
    pick(0,[]);return levels;
  }
  for(const [tag,rows] of Object.entries(seed)){
    const base=new Map(),values=new Set();for(const [s,e]of rows){const k=id(s);
      if(!base.has(k))base.set(k,[]);base.get(k).push(e);s.forEach(x=>values.add(x));}
    const universe=[...values].sort((a,b)=>a-b);
    let prev=new Map([...base.keys()].map(k=>[k,k.split(",").map(Number)]));
    result[tag]={};
    for(let n=6;n<=maxOutside;n++){
      const chosen=new Map();
      for(const v of prev.values())for(const z of universe){
        if(z<=v[v.length-1])continue;
        const s=v.concat(z);
        if(s.every((_,i)=>prev.has(id(s.filter((_,j)=>i!==j)))))chosen.set(id(s),s);
      }
      const subs=sublists(n,5),solutions=new Map(),slots=n*(n-1)/2;
      let conflicts=0,visits=0;
      for(const s of chosen.values()){
        const constraints=subs.map(sub=>{
          const s5=id(sub.map(i=>s[i]));
          const indices=[];for(let j=1;j<5;j++)for(let i=0;i<j;i++)indices.push(edge(sub[i],sub[j]));
          return {indices,profiles:base.get(s5)};
        }).sort((a,b)=>a.profiles.length-b.profiles.length);
        const data=Array(slots).fill(-1);
        function visit(t){visits++;
          if(t===constraints.length){if(data.includes(-1))throw Error("unassigned edge");
            const k=id(s)+"|"+data.join("");if(solutions.has(k))throw Error("multiple leaves for one colouring");
            solutions.set(k,[s,data.join("")]);return;}
          const {indices,profiles}=constraints[t];
          for(const colors of profiles){
            if(indices.some((v,j)=>data[v]!==-1&&data[v]!==Number(colors[j]))){conflicts++;continue;}
            const changed=[];for(let j=0;j<indices.length;j++){
              const v=indices[j];if(data[v]===-1){changed.push(v);data[v]=Number(colors[j]);}}
            visit(t+1);for(const v of changed)data[v]=-1;
          }
        }
        visit(0);
      }
      result[tag][n]={signatureSets:chosen.size,visited:visits,conflicts,solutions:[...solutions.keys()].sort()};
      prev=chosen;
    }
  }
  return result;
}
const seed=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
const expected=JSON.parse(fs.readFileSync(process.argv[3],'utf8'));
const actual=joinAllFiveFaces(seed,9);
for(const [tag,stages] of Object.entries(actual))for(const [m,words] of Object.entries(stages)){
  const list=expected.cards[Number(m)+4][tag].map(([keys,edges])=>keys.join(',')+'|'+edges).sort();
  if(JSON.stringify(list)!==JSON.stringify(words.solutions))throw Error('clique replay differs at '+tag+'/'+m);
  console.log(tag,m,words.signatureSets,words.solutions.length,words.visited,words.conflicts);
}
