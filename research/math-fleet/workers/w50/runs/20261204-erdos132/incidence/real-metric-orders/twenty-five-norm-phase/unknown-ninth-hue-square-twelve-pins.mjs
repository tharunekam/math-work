import {I,add,sub,mul,div,sqrt} from "./matched-small-fixed-spectra.mjs";
// Outward 112-bit interval arithmetic; retain every ambiguous physical edge.
const H=[1,3,4,7,9,12,13,16],inter=(a,b)=>a[0]<=b[1]&&b[0]<=a[1],zero=I(0),target=I(12);
function exceptionalRadii(){
 const roots=[];
 function put(p){if(p&&p[1]>0n)roots.push(p);}
 put(I(36));
 for(const u of H){const h=sqrt(I(576-12*u));put(add(I(24),h));put(sub(I(24),h));}
 for(const u of H)for(const v of H)if(u<=v){
  const B=24*u+24*v-u*v,C=12*(u-v)**2,Z=sqrt(I(B*B-48*C));if(!Z)continue;
  if(u!==v)put(div(sub(I(B),Z),I(24)));
  put(div(add(I(B),Z),I(24)));
 }
 return roots;
}
function anchorGraph(P){
 const abs=z=>z[0]<=0n&&z[1]>=0n?[0n,mul(z,z)[1]]:mul(z,z);
 const xy=[[I(0),I(0)],[I(24),I(0)]];
 for(const a of P)for(const b of P){const x=add(target,sub(a,b)),y=sqrt(sub(mul(I(48),a),abs(x)));if(!y)continue;
  xy.push([x,y]);if(y[1]>0n)xy.push([x,[ -y[1],-y[0] ]]);
 }
 const n=xy.length,edge=Array.from({length:n},()=>new Uint8Array(n)),red=Array.from({length:n},()=>new Uint8Array(n));
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){
  const ds=div(add(abs(sub(xy[i][0],xy[j][0])),abs(sub(xy[i][1],xy[j][1]))),I(48));
  if(P.some(z=>inter(z,ds)))edge[i][j]=edge[j][i]=1;
  if(inter(ds,target))red[i][j]=red[j][i]=1;
 }
return {n,edge,red};
}
function fourPinned(q){
 const {n,edge,red}=anchorGraph([...H.map(I),q]);
 let anchors=0,leaves=0,size=0,maxExcess=-999,maxBy={};
 const ids=Array.from({length:n-2},(_,i)=>i+2).filter(x=>edge[0][x]&&edge[1][x]);
 for(let i=0;i<ids.length;i++)for(let j=0;j<i;j++){
   const u=ids[i],v=ids[j];if(!red[0][u]||!red[0][v]||!edge[u][v])continue;
   anchors++;const S=[0,1,u,v],A=ids.filter(w=>edge[u][w]&&edge[v][w]);
   let e=0;for(let i=0;i<4;i++)for(let j=0;j<i;j++)e+=red[S[i]][S[j]];
   function visit(B,edges){
    const m=S.length;size=Math.max(size,m);maxBy[m]=Math.max(maxBy[m]||0,edges);
    maxExcess=Math.max(maxExcess,m*(m-1)/2+2*edges-10*m);
    for(let i=0;i<B.length;i++){const w=B[i],newEdges=S.reduce((a,p)=>a+red[w][p],edges);S.push(w);visit(B.slice(i+1).filter(k=>edge[w][k]),newEdges);S.pop();}
    leaves++;
   }visit(A,e);
 }
 return {anchors,leaves,size,maxExcess,maxBy};
}
function largeHexagon(){
 const {n,edge,red}=anchorGraph(H.map(I)),path=[0,1],maxBy={};let visited=0;
 function large(A,e){
  const m=path.length;if(m+A.length<18)return;visited++;
  if(m>=18)maxBy[m]=Math.max(maxBy[m]||0,e);
  for(let i=0;i<A.length;i++){
   if(m+A.length-i<18)break;
   const a=A[i],d=path.reduce((z,p)=>z+red[a][p],e);path.push(a);large(A.slice(i+1).filter(b=>edge[a][b]),d);path.pop();
  }
 }
 large(Array.from({length:n-2},(_,i)=>i+2).filter(i=>edge[i][0]&&edge[i][1]),1);
 return {visited,maxBy};
}
const roots=exceptionalRadii();if(roots.some(q=>inter(q,I(19))||inter(q,I(21))))throw Error("known ninth palette has a three-neighbor pin");
const rows=roots.map(q=>({q:q.map(String),...fourPinned(q)})),large=largeHexagon();
const anchors=rows.reduce((n,r)=>n+r.anchors,0),visits=rows.reduce((n,r)=>n+r.leaves,0),maximum=Math.max(...rows.map(r=>r.size)),weighted=Math.max(...rows.map(r=>r.maxExcess));
if(roots.length!==81||anchors!==413||visits!==1175||maximum!==11||weighted!==-24)throw Error("exceptional physical inventory changed");
if(JSON.stringify(large.maxBy)!==JSON.stringify({18:9,19:9}))throw Error("large hexagon square-twelve bound");
console.log(JSON.stringify({roots:roots.length,anchors,visits,maximum,weighted,large,rows},null,2));
