function testGrid(width,height,triangular){
const kPoints=width*height;
const points = Array.from({length:kPoints}, (_,i)=>[i%width,Math.floor(i/width)]);
const masks = Array.from({length:65},()=>new Uint16Array(kPoints));
for(let i=0;i<kPoints;i++)for(let j=0;j<kPoints;j++)if(i!==j){
  const d=(points[i][0]-points[j][0])**2+(points[i][1]-points[j][1])**2+(triangular?(points[i][0]-points[j][0])*(points[i][1]-points[j][1]):0);
  masks[d][i]|=1<<j;
}
const pop=new Uint8Array(1<<kPoints);
for(let i=1;i<pop.length;i++)pop[i]=pop[i>>1]+(i&1);
let configurations=0,rankRows=0,vertexRows=0,leafBoundEqualities=0,diameterEqualities=0;
for(let set=1;set<pop.length;set++){
  const n=pop[set]; if(n<2)continue;
  configurations++;let k=0;
  for(let d=64;d>0;d--){
    const N=masks[d],degs=Array(kPoints).fill(0);let edges2=0,B=0;
    for(let x=0;x<kPoints;x++)if(set&(1<<x)){
      degs[x]=pop[set&N[x]];edges2+=degs[x];if(degs[x]>=2)B|=1<<x;
    }
    if(!edges2)continue;
    k++;rankRows++;
    for(let x=0;x<kPoints;x++)if(set&(1<<x)){
      if(pop[B&N[x]]>4*k-2)throw Error('nonleaf-neighbour bound');
      vertexRows++;
    }
    if(edges2%2)throw Error('unpaired');
    const edges=edges2/2,cap=n+(2*k-2)*pop[B];
    if(edges>cap||cap>(2*k-1)*n)throw Error('multiplicity bound');
    if(edges===cap){leafBoundEqualities++;if(k===1)diameterEqualities++}
  }
}
return {grid:[width,height],triangular,configurations,rankRows,vertexRows,leafBoundEqualities,diameterEqualities};
}
console.log(JSON.stringify([testGrid(4,4,false),testGrid(4,3,true)],null,2));
