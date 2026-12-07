"use strict";
function main() {
  const triples=[];
  for(let a=0;a<10;a++) for(let b=a+1;b<10;b++) for(let c=b+1;c<10;c++) triples.push([a,b,c]);
  const pairs=[];
  for(let a=0;a<4;a++) for(let b=a+1;b<4;b++) pairs.push([a,b]);
  let triplePairs=0, covers=0;
  for(let i=0;i<triples.length;i++) for(let j=i;j<triples.length;j++){
    triplePairs++;
    if(pairs.every(p=>[triples[i],triples[j]].some(t=>p.every(x=>t.includes(x))))) covers++;
  }
  if(covers) throw Error("two-triple pair cover");
  const profiles=[];
  function partitions(n,max,prefix){
    if(n===0){
      if(prefix.length<2) return;
      const lower=prefix.reduce((s,k)=>s+3*k-k*(k-1)/2,0);
      profiles.push({partition:prefix,lower});
      return;
    }
    for(let k=Math.min(n,max);k>=1;k--) partitions(n-k,k,[...prefix,k]);
  }
  partitions(3,3,[]); partitions(4,4,[]);
  const feasible=profiles.filter(p=>p.lower<=8);
  if(feasible.length!==1 || feasible[0].partition.join(",")!=="2,1" || feasible[0].lower!==8) throw Error("unexpected profile");
  return {triples:triples.length,triplePairs,covers,profiles,feasible};
}
console.log(JSON.stringify(main(),null,2));
