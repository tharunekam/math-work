export function deformBare(tiles,options={}){
 const n=tiles.length,side=options.side??470,info=buildContactDags(tiles,options),labels=tiles.map(t=>t[0]),coordinates=tiles.map(t=>t.slice());
 const change=options.change??[],values=change.map(i=>labels[i]);
 for(let i=0;i<change.length;i++)labels[change[i]]=values[(i+1)%change.length];
 let randomState=options.placementSeed??669;
 const rand=()=>((randomState=(Math.imul(randomState,1664525)+1013904223)>>>0)/4294967296);
 const critical=[];
 for(const d of [0,1]){
  const g=info.ds[d],o=info.order[d],low=new Int32Array(n),high=Int32Array.from(labels,k=>side-k);
  for(let j=0;j<n;j++){const u=o[j];for(let p=g.starts[j];p<g.starts[j+1];p++){const v=g.p[p];low[u]=Math.max(low[u],low[v]+labels[v]);}}
  for(let j=n-1;j>=0;j--){const u=o[j];for(let p=g.starts[j];p<g.starts[j+1];p++){const v=g.p[p];high[v]=Math.min(high[v],high[u]-labels[v]);}}
  critical.push(Array.from(low,(v,i)=>v===high[i]));
  const strategy=options.strategy??Math.floor(rand()*5);
  for(let j=0;j<n;j++){const u=o[j];let a=0;for(let p=g.starts[j];p<g.starts[j+1];p++){const v=g.p[p];a=Math.max(a,coordinates[v][1+d]+labels[v]);}
   if(a>high[u])return{status:"contradiction"};
   coordinates[u][1+d]=strategy===0?a:strategy===1?high[u]:strategy===2?(rand()<.5?a:high[u]):a+Math.floor(rand()*(high[u]-a+1));}
 }
 for(let i=0;i<n;i++){coordinates[i][0]=labels[i];coordinates[i][3]=coordinates[i][4]=labels[i];}
 const both=labels.filter((_,i)=>critical[0][i]&&critical[1][i]);
 return{status:"positive",tiles:coordinates,shared:both};
}