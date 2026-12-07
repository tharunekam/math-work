import {enumerateLevelGraphs,squareNetworkCandidates} from "../paired-complements/minimum_domino_order.mjs";
import {recoverCoordinates} from "./rectangle_interval_squares.mjs";
import {hasStraightCut} from "./free_aspect_rectangles.mjs";

// A primitive non-slicing rectangular domino dissection is a positive
// integral realization of one weighted Dirichlet network. Fixing each edge's
// 1:2 orientation determines all level ratios, and normalization removes scale.
export function primeDominoRectangles(order,maximumLabel,onlyLevel=null){
 const stats={graphs:0,candidateGraphs:0,orientations:0,strict:0,distinct:0,realized:0,geometryNodes:0},positive=new Map();
 const levels=enumerateLevelGraphs(order,(v,edges)=>{
  stats.graphs++;const top=v-1;
  if(edges.filter(x=>x[0]===0).length<2||edges.filter(x=>x[1]===top).length<2)return;
  for(let j=1;j<top;j++)if(!edges.some(([a,b])=>a<j&&j<b))return;
  stats.candidateGraphs++;
  const r=squareNetworkCandidates(v,edges,maximumLabel);
  stats.orientations+=r.stats.patterns;stats.strict+=r.stats.strict_levels;stats.distinct+=r.stats.distinct;
  for(const a of r.candidates){
    const mask=a.strips.reduce((b,[k])=>b|1n<<BigInt(k-1),0n).toString(16),key=[Math.min(a.width,a.height),Math.max(a.width,a.height),mask].join("/");
    if(positive.has(key))continue;
    const [tiles,nodes]=recoverCoordinates(a.width,a.height,a.strips);stats.geometryNodes+=nodes;
    if(!tiles||hasStraightCut(a.width,a.height,tiles))continue;
    let area=0;const all=new Set();
    for(let i=0;i<tiles.length;i++){
      const [k,x,y,w,h]=tiles[i];if(all.has(k)||k<1||k>maximumLabel||Math.min(w,h)!==k||Math.max(w,h)!==2*k||x<0||y<0||x+w>a.width||y+h>a.height)throw Error("Invalid domino");
      all.add(k);area+=w*h;for(let j=0;j<i;j++){const [,c,d,p,q]=tiles[j];if(x<c+p&&c<x+w&&y<d+q&&d<y+h)throw Error("Overlap");}
    }
    if(area!==a.width*a.height)throw Error("Uncovered cells");stats.realized++;
    positive.set(key,{width:a.width,height:a.height,mask,tiles});
  }
 },onlyLevel);
 return {order,maximumLabel,levels,stats,positive:[...positive.values()]};
}