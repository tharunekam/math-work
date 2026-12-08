import {I,add,sub,mul,div,sqrt} from "./matched-small-fixed-spectra.mjs";
// The forced twelve-site five-hue palette. Consider the two possible relative orders of the sixth hue.
const H=[1,3,4,7,9];
function run(R,low){
const inter=(a,b)=>a[0]<=b[1]&&b[0]<=a[1],zero=I(0),target=I(R);
function exceptionalRadii(){
 const roots=[];
 function put(p){if(p&&p[1]>0n)roots.push(p);}
 put(I(3*R));
 for(const u of H){const h=sqrt(I(4*R*R-R*u));put(add(I(2*R),h));put(sub(I(2*R),h));}
 for(const u of H)for(const v of H)if(u<=v){
  const B=2*R*(u+v)-u*v,C=R*(u-v)**2,Z=sqrt(I(B*B-4*R*C));if(!Z)continue;
  if(u!==v)put(div(sub(I(B),Z),I(2*R)));
  put(div(add(I(B),Z),I(2*R)));
 }
 return roots;
}
function anchorGraph(P){
 const abs=z=>z[0]<=0n&&z[1]>=0n?[0n,mul(z,z)[1]]:mul(z,z);
 const xy=[[I(0),I(0)],[I(2*R),I(0)]];
 for(const a of P)for(const b of P){const x=add(target,sub(a,b)),y=sqrt(sub(mul(I(4*R),a),abs(x)));if(!y)continue;
  xy.push([x,y]);if(y[1]>0n)xy.push([x,[ -y[1],-y[0] ]]);
 }
 const n=xy.length,edge=Array.from({length:n},()=>new Uint8Array(n)),red=Array.from({length:n},()=>new Uint8Array(n));
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){
  const ds=div(add(abs(sub(xy[i][0],xy[j][0])),abs(sub(xy[i][1],xy[j][1]))),I(4*R));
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

const roots=exceptionalRadii(),rows=roots.filter(q=>low?q[0]<=I(9)[1]:q[1]>=I(9)[0]).map(q=>({q:q.map(String),...fourPinned(q)}));
let maxDegreeExcess=-100,maxWeighted=-100,maxSize=0,visits=0;
for(const row of rows){visits+=row.leaves;for(const [size,f]of Object.entries(row.maxBy)){const m=+size;maxDegreeExcess=Math.max(maxDegreeExcess,f-m);maxWeighted=Math.max(maxWeighted,m*(m-1)/2+2*f-7*m);maxSize=Math.max(maxSize,m);}}
return {R,low,rootInstances:roots.length,relevant:rows.length,visits,maxSize,maxDegreeExcess,maxWeighted,rows};
}
const low=run(4,true),high=run(9,false);
if(low.relevant!==18||high.relevant!==18||low.maxDegreeExcess!==0||high.maxWeighted!==-12||low.maxSize!==6||high.maxSize!==6)throw Error("sixth-hue pin certificate changed");
console.log(JSON.stringify({low,high},null,2));
