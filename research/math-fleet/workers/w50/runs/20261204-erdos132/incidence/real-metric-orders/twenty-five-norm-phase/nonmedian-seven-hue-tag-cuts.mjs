// Weight certificates for the three cyclic types containing seven true colours in five nonmedian tags.
// Types are T (triangle), R (rhombus), V (120-degree triple), S (short pair), P (single arbitrary point).
const shapes={"T":[[-1,0,1]],"R":[[-2,-1,0,1],[2,1,0,-1],[-1,0,0,1]],"V":[[0,0,1],[0,0,-1],[0,1,3],[0,-1,-3],[1,3,4],[-1,-3,-4]],"S":[[0,1],[0,2]],"P":[[0]]};
const specs=[{w:[1,0,0,0,0],demand:3},{w:[1,1,0,1,0],demand:5},{w:[1,0,1,0,0],demand:4}];
const mod=x=>(x%5+5)%5;
const bounds=specs.map(({w,demand})=>{
 const cap={};for(const [a,A]of Object.entries(shapes))for(const [b,B]of Object.entries(shapes)){
  let maximum=0;for(const X of A)for(const Y of B)for(let shift=0;shift<5;shift++){
   let tally=0;for(const x of X)for(const y of Y)tally+=w[mod(shift+x-y)];
   maximum=Math.max(maximum,tally);
  }cap[a+b]=maximum;
 }return {cap,demand};
});
export function paysNonmedianSeven(pairs,L){
 return bounds.some(({demand,cap})=>Object.entries(pairs).reduce((z,[name,m])=>z+cap[name]*m,0)>=demand*L);
}
if(process.argv[1]&&import.meta.url===(await import("node:url")).pathToFileURL(process.argv[1]).href)console.log(JSON.stringify(bounds));
