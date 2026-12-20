function parts(m) {
  const out=[];
  function go(p,last){if(p.length===m){out.push(p);return;}for(let i=0;i<=last+1;i++)go(p.concat(i),Math.max(i,last));}
  go([0],0);return out;
}
function graphs(a,b){
  const n=a.length,l=Math.max(...a)+1,r=Math.max(...b)+1,la=Array(l).fill(0),rb=Array(r).fill(0),cell=Array.from({length:l},()=>Array(r).fill(0)),adj=Array.from({length:l+r},()=>[]);
  for(let i=0;i<n;i++){la[a[i]]++;rb[b[i]]++;cell[a[i]][b[i]]++;}
  for(let i=0;i<l;i++)for(let j=0;j<r;j++){
    const h=n-la[i]-rb[j]+cell[i][j];if(h===0)return null;
    if(h===1){adj[i].push(l+j);adj[l+j].push(i);}
  }
  const seen=new Set(),components=[];
  for(let i=0;i<adj.length;i++)if(adj[i].length&&!seen.has(i)){let todo=[i],d=0,v=0;
    while(todo.length){const x=todo.pop();if(seen.has(x))continue;seen.add(x);v++;d+=adj[x].length;if(adj[x].length>2)throw Error('degree');for(const y of adj[x])if(!seen.has(y))todo.push(y);}
    const e=d/2;components.push((e===v?'C':'P')+e);
  }return [cell.every(row=>row.every(x=>x<2)),components];
}
function census(m){const t=parts(m),raw={},simple={};let tried=0,feasible=0,sparse=0;
  for(const a of t)for(const b of t){tried++;const out=graphs(a,b);if(!out||!out[1].length)continue;feasible++;if(out[0])sparse++;for(const k of out[1]){raw[k]=(raw[k]||0)+1;if(out[0])simple[k]=(simple[k]||0)+1;}}
  return {m,partitionPairs:tried,instancesWithOneHoleAndNoFullPair:feasible,simpleIncidenceInstances:sparse,componentCounts:raw,simpleComponentCounts:simple};
}
const result = [3,4,5,6].map(census);
console.log(JSON.stringify(result,null,2));
