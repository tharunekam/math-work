'use strict';

function permutations(values,visit,prefix=[]) {
  if(!values.length){visit(prefix);return;}
  for(let i=0;i<values.length;i++){
    permutations(values.slice(0,i).concat(values.slice(i+1)),visit,prefix.concat(values[i]));
  }
}

function run(maximumPalette=7,maximumSites=7) {
  let extensions=0,emptySupports=0,paddedSupports=0,permutationsChecked=0,directedEdges=0;
  const bySizes=[];
  for(let b=0;b<=maximumPalette;b++)for(let a=0;a<=b;a++){
    let cases=0;
    for(let mask=0;mask<(1<<a);mask++){
      const used=Array.from({length:a},(_,i)=>i).filter(i=>mask&(1<<i));
      const partial=Array(a).fill(null);
      const occupied=new Set();
      function choose(at){
        if(at<used.length){
          for(let colour=0;colour<b;colour++)if(!occupied.has(colour)){
            occupied.add(colour);partial[used[at]]=colour;
            choose(at+1);
            occupied.delete(colour);partial[used[at]]=null;
          }
          return;
        }
        const available=Array.from({length:b},(_,i)=>i).filter(i=>!occupied.has(i));
        const total=partial.slice();
        let next=0;
        for(let i=0;i<a;i++)if(total[i]===null)total[i]=available[next++];
        if(new Set(total).size!==a || total.some(i=>i<0 || i>=b || i===undefined))throw Error('invalid completed injection');
        if(used.some(i=>total[i]!==partial[i]))throw Error('used colour changed');
        cases++;extensions++;
        if(!used.length)emptySupports++;
        if(used.length<a)paddedSupports++;
      }
      choose(0);
    }
    bySizes.push({a,b,cases});
  }
  for(let n=0;n<=maximumSites;n++){
    permutations(Array.from({length:n},(_,i)=>i),site=>{
      const inverse=Array(n);
      site.forEach((target,source)=>{inverse[target]=source;});
      const colour=[4,1,5,0,3,2];
      const labels=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>(Math.min(i,j)*11+Math.max(i,j)*7)%6));
      const target=Array.from({length:n},()=>Array(n));
      for(let i=0;i<n;i++)for(let j=0;j<n;j++)target[site[i]][site[j]]=colour[labels[i][j]];
      for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(i!==j){
        if(target[i][j]!==colour[labels[inverse[i]][inverse[j]]])throw Error('inverse site order');
        directedEdges++;
      }
      permutationsChecked++;
    });
  }
  const paddedExample={x:[1,99],y:[42,1,50],used:[0],map:[1,0]};
  if(paddedExample.y[paddedExample.map[0]]!==paddedExample.x[0] ||
      paddedExample.y[paddedExample.map[1]]===paddedExample.x[1])throw Error('padded example');
  return {maximumPalette,maximumSites,extensions,emptySupports,paddedSupports,
    permutationsChecked,directedEdges,bySizes,paddedExample,violations:0,
    sourceCommit:'b2ab7d9e95652589f410adc971c21f7270cc2371',nativeLean:'pending'};
}
module.exports={run};
if(require.main===module)process.stdout.write(JSON.stringify(run(),null,2)+'\n');
