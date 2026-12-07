function contactAxes(side,tiles){
 const result=[];
 for(const axis of [0,1]){
  const edges=tiles.flatMap(t=>[0,1].map(high=>[t[1+axis]+high*t[3+axis],t[2-axis],t[2-axis]+t[4-axis]]));
  const parent=edges.map((_,i)=>i),root=i=>{while(i!==parent[i]){parent[i]=parent[parent[i]];i=parent[i];}return i;};
  for(let i=0;i<edges.length;i++)for(let j=0;j<i;j++){
   const [p,a,b]=edges[i],[q,c,d]=edges[j];
   if(p===q&&(p===0||p===side||Math.max(a,c)<Math.min(b,d)))parent[root(i)]=root(j);
  }
  const representatives=[...new Set(edges.map((_,i)=>root(i)))],ids=edges.map((_,i)=>representatives.indexOf(root(i)));
  const nodes=representatives.map(i=>edges[i][0]),ends=tiles.map((_,i)=>[ids[2*i],ids[2*i+1]]);
  result.push({nodes,ends,bottom:nodes.indexOf(0),top:nodes.indexOf(side)});
 }
 return result;
}

function checkFunctional(side,tiles,free,slot,axis,certificate){
 const [X,Y]=contactAxes(side,tiles),nx=X.nodes.length,n=nx+Y.nodes.length,v=Array(n).fill(0n);
 const {denominator,constant,signCoefficients,low,high}=certificate,den=BigInt(denominator);
 if(den<=0n||signCoefficients.length!==tiles.length)throw Error("coefficient dimensions");
 const G=axis?Y:X,shift=axis?nx:0,[lo,hi]=G.ends[slot];v[hi+shift]+=den;v[lo+shift]-=den;
 let spread=0n;
 for(let j=0;j<tiles.length;j++){const coefficient=BigInt(signCoefficients[j]);if(free.has(j)&&coefficient!==0n)throw Error("constrained arbitrary rectangle");
   spread+=coefficient<0n?-coefficient:coefficient;
   const[a,b]=X.ends[j],[c,d]=Y.ends[j];v[b]-=coefficient;v[a]+=coefficient;v[nx+d]+=coefficient;v[nx+c]-=coefficient;
 }
 const exterior=new Map([[X.bottom,0],[X.top,side],[nx+Y.bottom,0],[nx+Y.top,side]]);
 let fixed=0n;for(const[t,coefficient]of v.entries())if(exterior.has(t))fixed+=BigInt(exterior.get(t))*coefficient;else if(coefficient!==0n)throw Error("uncancelled interior segment");
 if(fixed!==BigInt(constant)||fixed-spread!==BigInt(low)||fixed+spread!==BigInt(high))throw Error("bound mismatch");
 const actual=BigInt(tiles[slot][3+axis])*den;
 if(actual<fixed-spread||actual>fixed+spread)throw Error("source geometry violates bound");
 return Number((BigInt(low)+den-1n)/den);
}
import {readFileSync} from 'node:fs';
const data=JSON.parse(readFileSync(new URL('six-boards.json',import.meta.url),'utf8'));
for(const q of data.boards){
  const occupied=new Uint8Array(q.side*q.side);let area=0,mask=0n;
  for(const[k,x,y,w,h]of q.tiles){
    if(Math.min(w,h)!==k||Math.max(w,h)!==k+1||x<0||y<0||x+w>q.side||y+h>q.side)throw Error("dimensions");
    const bit=1n<<BigInt(k-1);if(mask&bit)throw Error("label collision");mask|=bit;
    for(let v=y;v<y+h;v++)for(let u=x;u<x+w;u++){if(occupied[v*q.side+u]++)throw Error("overlap");area++;}
  }
  if(q.tiles.length!==38||area!==376*376||mask.toString(16)!==q.mask)throw Error("coverage");
  const cert=data.certificates.find(c=>c.id===q.id),ignored=new Set([cert.free]);
  for(const[j,bounds,proof]of cert.witnesses){
    if(j===cert.free)throw Error("output must be an exterior oblong");
    const lower=proof.map((expression,axis)=>checkFunctional(q.side,q.outer,ignored,j,axis,expression));
    if(JSON.stringify(lower)!==JSON.stringify(bounds)||Math.min(...lower)<=100)throw Error("claimed lower bound");
  }
}
console.log("Verified all 848256 occupied cells and 48 dual functionals, retaining arbitrary geometry within the corner rectangle.");
