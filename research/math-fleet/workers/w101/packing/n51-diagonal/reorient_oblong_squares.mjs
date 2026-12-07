// node reorient_oblong_squares.mjs > reoriented-squares.json
// Each connected interval of collinear overlapping tile edges has one
// coordinate. Point contacts may separate. Feasibility is checked afterward
// directly from all tile coordinates and the area of the complete square.
// Each orientation gives a linear system with the same coefficient matrix
// and a signed unit right-hand side. Elimination is over exact integers.
import {readFileSync} from "node:fs";
import {gunzipSync} from "node:zlib";

function read(name) {
  return JSON.parse(readFileSync(new URL(name, import.meta.url), "utf8"));
}

function inputs() {
  const records = [
    ...read("./N36-three-board-smallest-anchors.json").records,
    ...read("./N38-standalone-side-anchor-checkpoint.json").rows,
    ...read("./N38-fixed-cardinality-subfrontier.json").records
  ];
  const boards = [];
  for (const row of records) {
    const out = gunzipSync(Buffer.from(row.at(-1), "base64")).toString("utf8");
    for (const line of out.split("\n")) {
      if (!line.startsWith("witness ")) continue;
      const [,side,mask,...fields] = line.split(/\s+/);
      boards.push([Number(side),mask,fields.map(field => field.split(",").map(Number))]);
    }
  }
  return boards;
}

function reorient(side,tiles,limit) {
 const edges=[];
 for(const [,x,y,w,h] of tiles)edges.push([0,x,y,y+h],[0,x+w,y,y+h],[1,y,x,x+w],[1,y+h,x,x+w]);
 const par=edges.map((e,i)=>i);
 function root(i){while(i!==par[i]){par[i]=par[par[i]];i=par[i];}return i;}
 for(let i=0;i<edges.length;i++)for(let j=0;j<i;j++){const [a,c,l,r]=edges[i],[b,d,u,v]=edges[j];if(a===b&&c===d&&(c===0||c===side||Math.max(l,u)<Math.min(r,v)))par[root(i)]=root(j);}
 const roots=[...new Set(edges.map((_,i)=>root(i)))],ids=edges.map((_,i)=>roots.indexOf(root(i))),n=roots.length,eqs=[];
 function eq(items){const row=Array(n+tiles.length).fill(0n);for(const [k,v] of items)row[k]+=BigInt(v);eqs.push(row);}
 function boundary(axis,c){return ids[edges.findIndex(e=>e[0]===axis&&e[1]===c)];}
 eq([[boundary(0,0),1]]);eq([[boundary(1,0),1]]);eq([[boundary(0,side),1],[boundary(1,side),-1]]);
 for(let i=0;i<tiles.length;i++){const [l,r,b,t]=ids.slice(4*i,4*i+4);eq([[r,1],[l,-1],[t,-1],[b,1],[n+i,1]]);}
 function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){let t=a%b;a=b;b=t;}return a;}
 let idx=0,piv=[];
 for(let c=0;c<n&&idx<eqs.length;c++){
 let p=idx;while(p<eqs.length&&eqs[p][c]===0n)p++;
 if(p===eqs.length)continue;[eqs[p],eqs[idx]]=[eqs[idx],eqs[p]];
 let a=eqs[idx][c];for(let i=0;i<eqs.length;i++)if(i!==idx&&eqs[i][c]){
 let b=eqs[i][c];let v=eqs[i].map((z,j)=>a*z-b*eqs[idx][j]);let g=v.reduce(gcd,0n);if(g>1n)v=v.map(z=>z/g);eqs[i]=v;}
 piv.push(c);idx++;
 }
 if(piv.length!==n)throw Error("rank deficient");
 const count=tiles.length,total=1<<count,upper=new Map();
 const rhs=eqs.map(row=>row.slice(n).map(Number)),den=eqs.map((row,j)=>j<n?Number(row[piv[j]]):0);
 if(rhs.some(row=>row.reduce((a,x)=>a+Math.abs(x),0)>2**48)||den.some(x=>!Number.isSafeInteger(x)))throw Error("integer bound");
 const sum=rhs.map(row=>-row.reduce((a,x)=>a+x,0));
 const cols=Array.from({length:count},(_,i)=>rhs.map(row=>row[i]));
 const sideId=boundary(0,side);let good=0,integral=0,areaHits=0;
 for(let step=0;step<total;step++){
 if(step){let lsb=step&-step,k=31-Math.clz32(lsb),gray=step^(step>>1),gain=(gray&lsb)?2:-2;for(let j=0;j<sum.length;j++)sum[j]+=cols[k][j]*gain;}
 let invalid=false;for(let j=n;j<sum.length;j++)if(sum[j]!==0){invalid=true;break;}if(invalid)continue;
 const S=sum[sideId]/den[sideId];if(!Number.isInteger(S)||S<1||S*S>count*limit*(limit+1))continue;
 const values=new Array(n);for(let j=0;j<n;j++){const q=sum[j]/den[j];if(!Number.isInteger(q)||q<0||q>S){invalid=true;break;}values[j]=q;}if(invalid)continue;integral++;
 let area=0,mask=0n,res=[];
 for(let j=0;j<count;j++){const [a,b,c,d]=ids.slice(4*j,4*j+4),x=values[a],y=values[c],w=values[b]-x,h=values[d]-y,k=Math.min(w,h);
 if(k<1||k>limit||Math.abs(w-h)!==1){invalid=true;break;}const bit=1n<<BigInt(k-1);if(bit&mask){invalid=true;break;}mask|=bit;area+=w*h;res.push([k,x,y,w,h]);}
 if(invalid||area!==S*S)continue;areaHits++;
 for(let i=0;i<count&&!invalid;i++){const [,x,y,w,h]=res[i];for(let j=0;j<i;j++){const [,xx,yy,ww,hh]=res[j];if(x<xx+ww&&xx<x+w&&y<yy+hh&&yy<y+h){invalid=true;break;}}}
 if(invalid)continue;good++;upper.set(mask.toString(16),[S,res]);
 }
 return {total,integral,areaHits,good,upper};
}

const unique = new Map();
const totals = [0,0,0,0];
const boards = inputs();
for (let index = 0; index < boards.length; index++) {
  const [side, mask, tiles] = boards[index];
  const result = reorient(side, tiles, 256);
  if (!result.upper.has(mask)) throw Error("Input coordinates did not replay at seed " + index);
  const row = [result.total,result.integral,result.areaHits,result.good];
  row.forEach((value,j) => totals[j] += value);
  for (const [key,value] of result.upper) if (!unique.has(key)) unique.set(key,value);
}
console.log(JSON.stringify({source_boards:boards.length,
  totals, count:unique.size, squares:Array.from(unique)}));
