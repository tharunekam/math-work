import {readFileSync} from "node:fs";

function areaInventories(side, forbidden) {
  const choices = Array.from({length:side-1}, (_,i)=>i+1)
    .filter(k=>!forbidden.has(k)).reverse();
  const suffix = Array(choices.length+1).fill(0);
  for(let i=choices.length-1;i>=0;i--) suffix[i]=suffix[i+1]+choices[i]*(choices[i]+1);
  const masks = [];
  function visit(i, remaining, mask) {
    if(remaining===0) { masks.push(mask); return; }
    if(i===choices.length||remaining>suffix[i]) return;
    const k=choices[i], a=k*(k+1);
    if(a<=remaining) visit(i+1, remaining-a, mask|(1n<<BigInt(k-1)));
    visit(i+1, remaining, mask);
  }
  visit(0,side*side,0n);
  return masks;
}

function exactBoard(side,labels){
  const count=labels.length, all=(1<<count)-1, limit=(1n<<BigInt(side+1))-1n;
  const sums=new Array(all+1), power=Array.from({length:side+1},(_,k)=>1n<<BigInt(k));
  sums[0]=1n;
  function spans(mask){
    if(sums[mask]!==undefined)return sums[mask];
    const bit=mask & -mask, k=labels[31-Math.clz32(bit)], old=spans(mask^bit);
    sums[mask]=(old | (old<<BigInt(k)) | (old<<BigInt(k+1))) & limit;
    return sums[mask];
  }
  const heights=Array(side).fill(0),placed=[];
  let nodes=0;
  function search(mask){
    ++nodes;
    if(!mask)return placed.map(row=>row.slice());
    let y=side,x=0;
    for(let i=0;i<side;i++)if(heights[i]<y){y=heights[i];x=i;}
    const possible=spans(mask);
    for(const h of new Set(heights)){
      if(h===side)continue;
      if(!(power[side-h]&possible))return null;
      let gap=0;
      for(let i=0;i<=side;i++){
        if(i<side&&heights[i]<=h){gap++;continue;}
        if(gap&&!(power[gap]&possible))return null;
        gap=0;
      }
    }
    const largest=labels[31-Math.clz32(mask)];
    let longest=0,run=0;
    for(const h of heights){run=h<=side-largest?run+1:0;longest=Math.max(longest,run);}
    if(longest<largest)return null;
    let right=x+1;
    while(right<side&&heights[right]===y)right++;
    for(let i=count-1;i>=0;i--){
      const bit=1<<i,k=labels[i];
      if(!(mask&bit))continue;
      for(const [w,h] of [[k,k+1],[k+1,k]]){
        if(w>right-x||h>side-y)continue;
        for(let j=x;j<x+w;j++)heights[j]+=h;
        placed.push([k,x,y,w,h]); const result=search(mask^bit);
        if(result)return result;
        placed.pop();for(let j=x;j<x+w;j++)heights[j]-=h;
      }
    }
    return null;
  }
  const placement=search(all);
  return {nodes,placement};
}

function twoSquareCensus(side,maxLabel,limit){
 const side2=side*side, residues=Array.from({length:side2},()=>[]);for(let y=0;y<side2;y+=2)residues[y*y%side2].push(y);
 const isqrt=n=>{let t=BigInt(Math.floor(Math.sqrt(Number(n))));if(t*t>n)--t;while((t+1n)*(t+1n)<=n)++t;return Number(t);};
 const found=[];let modularCandidates=0;
 for(let n=2*maxLabel;n<=limit;n++){const N=BigInt(n),a=N*(N+1n)*(N+2n)/3n,rr=residues[Number(a%BigInt(side2))];if(!rr.length)continue;
  const cap=Math.floor(n/maxLabel),bot=a-BigInt(side*cap)**2n,top=a-BigInt(2*side)**2n;if(top<0n)continue;
  const low=bot<=0n?0:isqrt(bot-1n)+1,high=isqrt(top);
  for(const rem of rr){for(let y=low+(rem-low%side2+side2)%side2;y<=high;y+=side2){modularCandidates++;
   const r2=Number((a-BigInt(y)**2n)/BigInt(side2)),r=Math.floor(Math.sqrt(r2));if(y>0&&r>=2&&r<=cap&&r*r===r2)found.push([n,r,side*r,y]);}}
 }
 return {side,maxLabel,limit,modularCandidates,found:found.sort((a,b)=>a[0]-b[0]||a[1]-b[1])};
}

const primitive = JSON.parse(readFileSync(new URL("./positive-square-208.json",import.meta.url),"utf8"));
const partners=[];
for(const [scale,side] of [[3,12],[3,20],[3,30],[5,22],[0,16]]) {
  const excluded=new Set(scale?primitive.ordinaryScales.flatMap(j=>[scale*j-1,scale*j]):[]);
  const masks=areaInventories(side,excluded);
  const row={scale,side,areaInventories:masks.length,nodes:0,tilings:[]};
  for(const mask of masks) {
    const labels=Array.from({length:side-1},(_,i)=>i+1).filter(k=>mask&(1n<<BigInt(k-1)));
    if(labels.length>=31) throw Error("inventory bit mask out of range");
    const result=exactBoard(side,labels);
    row.nodes+=result.nodes;
    if(result.placement) row.tilings.push({mask:mask.toString(16),placement:result.placement});
  }
  partners.push(row);
}
console.log(JSON.stringify({partners,twoSquares:twoSquareCensus(104,30,1000000)},null,2));
