import fs from "node:fs";
import {fileURLToPath} from "node:url";
import {geometryOrders,orientByChains} from "./orient_sequence_chain.mjs";

/** Each permutation has a unique factorization into transpositions
 * (i,j), j<i, taken in increasing order of i. The number of factors
 * is n minus its number of cycles, the unrestricted transposition distance.
 * No rank bound is imposed on j, and intersecting supports are permitted.
 */
export function searchSlotAssignments(side,tiles,options={}) {
  const r=options.radius??2, minimumChanged=options.minimumDistance??0;
  const tileKind=options.tileKind??"oblong";
  const orders=options.orders??geometryOrders(tiles);
  if(!orders || !Number.isInteger(r) || r<0 || r>tiles.length ||
     !Number.isInteger(minimumChanged) || minimumChanged<0 || minimumChanged>r)
    throw Error("Invalid radius, minimum distance or dissection order");
  const labels=tiles.map(t=>t[0]), n=labels.length;
  const fixedOrders=orders.map(p=>p.slice());
  const [first,second]=fixedOrders,pos=new Int32Array(n);
  second.forEach((v,i)=>pos[v]=i);
  const horizontal=Array.from({length:n},()=>[]),vertical=Array.from({length:n},()=>[]);
  for(let j=0;j<n;j++)for(let i=0;i<j;i++){
    const a=first[i],b=first[j];
    (pos[a]<pos[b]?horizontal:vertical)[b].push(a);
  }
  const endX=new Int32Array(n),endY=new Int32Array(n);
  const margin=new Set(options.interiorLabels??[]);
  const marginLookup=new Uint8Array(1+Math.max(...labels));
  for(const label of margin)marginLookup[label]=1;
  const preferred=tiles.map(t=>Number(t[3]>t[4]));
  const counts=Array.from({length:r+1},(_,distance)=>({
    distance,assignments:0,shortSideExcluded:0,orientedExcluded:0,orientNodes:0
  }));
  let witness=null;
  function canUseShortSides() {
    for(const j of first){
      const k=labels[j], extra=marginLookup[k];
      let x=extra,y=extra;
      for(const p of horizontal[j])if(endX[p]>x)x=endX[p];
      for(const p of vertical[j])if(endY[p]>y)y=endY[p];
      endX[j]=x+k;endY[j]=y+k;
      if(endX[j]+extra>side || endY[j]+extra>side)return false;
    }
    return true;
  }
  const moves=[];
  function inspect(distance) {
    if(distance<minimumChanged)return;
    const stats=counts[distance];stats.assignments++;
    if(!canUseShortSides()){stats.shortSideExcluded++;return;}
    const hit=orientByChains(labels,first,second,side,{tileKind,preferred});
    stats.orientNodes+=hit.stats.nodes;
    if(hit.status==="INFEASIBLE"){stats.orientedExcluded++;return;}
    if(hit.status!=="WITNESS")throw Error("Unbounded orientation search was incomplete");
    witness={distance,moves:moves.map(e=>e.slice()),tiles:hit.witness};
  }
  function choose(start,distance){
    inspect(distance);
    if(witness || distance===r)return;
    for(let i=start;i<n;i++)for(let j=0;j<i;j++){
      [labels[i],labels[j]]=[labels[j],labels[i]];
      moves.push([i,j]);choose(i+1,distance+1);moves.pop();
      [labels[i],labels[j]]=[labels[j],labels[i]];
      if(witness)return;
    }
  }
  choose(1,0);
  return {side,orders:fixedOrders,originalLabels:tiles.map(t=>t[0]),radius:r,
    minimumDistance:minimumChanged,interiorLabels:[...margin],counts,witness};
}

if(process.argv[1]===fileURLToPath(import.meta.url)){
  const input=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
  console.log(JSON.stringify(searchSlotAssignments(input.side,input.tiles,input.options)));
}
