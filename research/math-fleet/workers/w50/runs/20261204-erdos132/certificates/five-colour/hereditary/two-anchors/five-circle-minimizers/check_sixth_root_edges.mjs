// Test both incidence arrangements in finite commutative groups by enumerating
// every normalized four-subset, every sixth-root step and every distinct second edge.
export function evidence(){
 const groups=[...Array.from({length:25},(_,i)=>[i+4]),[2,3],[2,6],[3,6],[2,12],[2,2,6],[3,3,3],[4,6]];
 let subsets=0,certified=0,edges=0,shared=0,disjoint=0;
 for(const sizes of groups){
 const N=sizes.reduce((a,b)=>a*b,1),coords=Array.from({length:N},(_,x)=>{const a=[];for(const m of sizes){a.push(x%m);x=Math.floor(x/m);}return a;});
 const idx=v=>v.reduceRight((n,x,i)=>n*sizes[i]+x,0),sub=coords.map(a=>coords.map(b=>idx(a.map((x,i)=>(x-b[i]+sizes[i])%sizes[i]))));
 const add=coords.map(a=>coords.map(b=>idx(a.map((x,i)=>(x+b[i])%sizes[i]))));
 const root=(a,k)=>coords[a].every((x,i)=>k*x%sizes[i]===0);
 for(let a=1;a<N;a++)for(let b=a+1;b<N;b++)for(let c=b+1;c<N;c++){
  subsets++;const S=[0,a,b,c],Q=new Set(S.flatMap(x=>S.map(y=>sub[x][y])));if(Q.size>7)continue;
  certified++;
  for(const z of S){if(!root(z,6)||root(z,2)||root(z,3))continue;
   for(const w of S)if(w!==0&&S.includes(add[w][z])){
    edges++;if(w===z||add[w][z]===0)shared++;else disjoint++;
    if(!S.every(x=>root(x,12)))throw Error('outside twelfth roots');
   }
  }
 }
 }
 return {groups:groups.length,normalized_four_subsets:subsets,quotient_bound_qualified:certified,two_oriented_edges:edges,shared,disjoint};
}
if(typeof process!=='undefined'&&process.argv[1]?.endsWith('check_sixth_root_edges.mjs'))console.log(JSON.stringify(evidence(),null,2));