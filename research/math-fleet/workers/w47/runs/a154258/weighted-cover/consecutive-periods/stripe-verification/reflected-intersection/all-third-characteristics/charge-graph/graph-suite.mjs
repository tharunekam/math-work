function testGraphs(){
 const S=32,G=4;let seed=19152917;function rng(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;}
 let scenarios=0,trials=0;
 function cdf(xs,cap){let n=0;for(const x of xs)n+=x<=cap;return n;}
 for(let e=0;e<2;e++)for(let test=0;test<400;test++){
  const f=[];for(let i=0;i<7+e;i++){const n=1+rng()%3,a=[];for(let j=0;j<n;j++)a.push(Math.max(G,rng()%19));f.push(a);}
  const A=f[0],B=f[1],C=f[2],D=f[3],E=e?f[4]:null,others=f.slice(4+e),H=B.flatMap(b=>C.map(c=>Math.max(b,c)));
  let brute=0,fast=0;
  const ban=(i,j)=>(i===0&&j>0&&j<=3+e)||(i===1&&j===2);
  function direct(i,weights){if(i<f.length){for(const z of f[i])direct(i+1,[...weights,z]);return;}
   trials++;const row=[...weights,G,G,G];for(let a=0;a<row.length;a++)for(let b=a+1;b<row.length;b++)for(let c=b+1;c<row.length;c++)if(!ban(a,b)&&!ban(a,c)&&!ban(b,c)&&row[a]+row[b]+row[c]>=S)return;brute++;}
  function weighted(i,row){if(i<others.length){for(const z of others[i])weighted(i+1,[...row,z]);return;}
   const [x,y,z]=[...row,G,G,G].sort((x,y)=>y-x);if(x+y+z>=S)return;const cap=S-1-x-y,pair=S-1-x;
   let picks=0;for(const h of H)if(h<=cap){if(!E){picks+=cdf(D,Math.min(cap,pair-h));continue;}
    for(const d of D)if(d<=Math.min(cap,pair-h))picks+=cdf(E,Math.min(cap,pair-h,pair-d,S-1-h-d));}
   fast+=cdf(A,cap)*picks;
  }
  direct(0,[]);weighted(0,[]);if(fast!==brute)throw Error('graph-count disagreement: '+JSON.stringify({e,test,fast,brute,f}));scenarios++;
 }
 return {scenarios,explicit_residue_choices:trials,edge_sets:2};
}
console.log(JSON.stringify(testGraphs()));
