function diameterThrackle(n){const edges=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)edges.push([a,b]);const bits=edges.map((_,i)=>1n<<BigInt(i)),all=(1n<<BigInt(edges.length))-1n;
 const compatible=edges.map(([a,b],i)=>edges.reduce((m,[x,y],j)=>a===x||a===y||b===x||b===y||a<x&&x<b&&b<y||x<a&&a<y&&y<b?m|bits[j]:m,0n));
 const masks=[];for(let m=0;m<2**n;m++){const v=Array.from({length:n},(_,i)=>i).filter(i=>m>>i&1);if(v.length===6)masks.push([m,edges.reduce((r,[a,b],i)=>(m>>a&1)&&(m>>b&1)?r|bits[i]:r,0n)]);}
 const total=[0,0,0],solutions=[],tree=[];const pop=x=>{let c=0;for(;x;x&=x-1n)c++;return c;};
 function search(chosen,available){let score=Infinity,best=0,b=0n;for(let j=0;j<masks.length;j++){let e=masks[j][1];if(chosen&e)continue;const t=available&e,k=pop(t);if(k<score){best=j;score=k;b=t;if(!k)break;}}if(score===Infinity){total[2]++;solutions.push(chosen);tree.push(0);return;}tree.push(masks[best][0]+1);if(!score){total[0]++;return;}total[1]++;for(let i=0;i<bits.length;i++)if(b&bits[i]){available&=~bits[i];search(chosen|bits[i],available&compatible[i]);}}
 search(0n,all);const expected=edges.reduce((v,[a,b],i)=>b-a===5||b-a===6?v|bits[i]:v,0n);if(solutions.length!==1||solutions[0]!==expected)throw Error('unexpected diameter graph');return {edges,compatible:compatible.map(String),masks:masks.map(z=>[z[0],z[1].toString()]),total,solution:expected.toString(),tree};}

const r=diameterThrackle(11);console.log(JSON.stringify({edges:r.edges.length,six_subsets:r.masks.length,states:r.tree.length,counts:r.total,solution:r.solution}));
