// Deterministic packing and exact unpruned neighborhood certificate builder.
function build(){
 const mod=x=>((x%3)+3)%3;
 const add=(a,b)=>mod(a%3+b%3)+3*mod(Math.floor(a/3)+Math.floor(b/3));
 const neg=a=>mod(-(a%3))+3*mod(-Math.floor(a/3));
 const sub=(a,b)=>add(a,neg(b));
 const mul=(a,b)=>mod((a%3)*(b%3)-Math.floor(a/3)*Math.floor(b/3))+3*mod((a%3)*Math.floor(b/3)+Math.floor(a/3)*(b%3));
 const pts=Array.from({length:81},(_,i)=>[Math.floor(i/9),i%9]);
 const labels=pts.map(a=>pts.map(b=>{const x=sub(a[0],b[0]),y=sub(a[1],b[1]);return sub(mul(x,x),mul(4,mul(y,y)))}));
 const palettes=[];let pack=0,searchCount=0,pairs=0,searchNodes=0;
 for(let a=1;a<9;a++)for(let b=a+1;b<9;b++)for(let c=b+1;c<9;c++)for(let d=c+1;d<9;d++){
  const pal=[a,b,c,d],edge=(u,v)=>pal.includes(labels[u][v]);
  let witness=null;
  function seek(chosen,P){
   if(chosen.length===9){witness=chosen.slice();return true}
   while(P.length&&chosen.length+P.length>=9){
    const v=P.pop();if(seek([...chosen,v],P.filter(w=>!edge(v,w))))return true;
   }
   return false;
  }
  seek([0],Array.from({length:80},(_,i)=>i+1).filter(v=>!edge(0,v)));
  if(witness){
   if(new Set(witness).size!==9)throw Error("duplicate");
   for(const u of witness)for(const v of witness)if(u!==v){if(edge(u,v))throw Error("packing");pairs++}
   pack++;palettes.push({pal,packing:witness});continue;
  }
  // Exact unpruned max recurrence, in increasing index order, for the eight
  // palettes whose complements have no 9-clique. This mirrors the Lean definition.
  let nodes=0;
  function bound(fuel,L){
   nodes++;
   if(!fuel||!L.length)return 0;
   const a=L[0],xs=L.slice(1);
   return Math.max(1+bound(fuel-1,xs.filter(x=>edge(a,x))),bound(fuel-1,xs));
  }
  const L=Array.from({length:81},(_,i)=>i).filter(v=>edge(0,v));
  const m=bound(81,L);
  if(m!==8)throw Error("unexpected neighborhood bound");
  searchNodes+=nodes;searchCount++;palettes.push({pal,neighborhood_max:m,recursion_nodes:nodes});
 }
 if(pack!==62||searchCount!==8||palettes.length!==70)throw Error("unexpected census");
 let translationChecks=0;
 for(let u=0;u<81;u++)for(let v=0;v<81;v++){
  const x=sub(pts[u][0],pts[v][0]),y=sub(pts[u][1],pts[v][1]),w=9*x+y;
  if(labels[u][v]!==labels[w][0])throw Error("translation");
  translationChecks++;
 }
 return {palettes,receipt:{palette_count:palettes.length,packing_palettes:pack,recurrence_palettes:searchCount,packing_ordered_pairs:pairs,recurrence_nodes:searchNodes,translation_checks:translationChecks,failures:0}}
}
const result=build();
console.log(JSON.stringify(result.receipt,null,2));
