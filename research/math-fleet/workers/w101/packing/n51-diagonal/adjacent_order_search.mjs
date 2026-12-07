import fs from "node:fs";
import {fileURLToPath} from "node:url";
import {orientByChains} from "./orient_sequence_chain.mjs";

// Each adjacent transposition in an order changes just one pair's forced
// separation axis. Check every distinct order pair in successive radius layers.
export function adjacentOrderSearch(labels,first,second,side,options={}) {
  const radius=options.radius??2;
  const kind=options.tileKind??"oblong";
  const cap=options.oracleCap??20000;
  const proposals=options.preferred??labels.map(()=>0);
  const n=labels.length;
  if(n>=127||!Number.isInteger(radius)||radius<0)throw Error("invalid order search");
  const encode=(a,b)=>String.fromCharCode(...a,...b);
  const decode=s=>[Array.from(s.slice(0,n),c=>c.charCodeAt(0)),Array.from(s.slice(n),c=>c.charCodeAt(0))];
  const initial=encode(first,second),seen=new Set([initial]),layers=[];
  let frontier=[initial];
  // Longest common or reversing subsequences weighted by k give lower
  // bounds for all choices of tile orientations in this pair of orders.
  const rank=new Int16Array(n),x=new Int16Array(n),y=new Int16Array(n);
  function lower(a,b){
    for(let i=0;i<n;i++)rank[b[i]]=i;
    let width=0,height=0;
    for(let p=0;p<n;p++){
      const j=a[p];let left=0,bottom=0;
      for(let q=0;q<p;q++){const k=a[q];if(rank[k]<rank[j])left=Math.max(left,x[k]);else bottom=Math.max(bottom,y[k]);}
      x[j]=left+labels[j];y[j]=bottom+labels[j];
      width=Math.max(width,x[j]);height=Math.max(height,y[j]);
      if(width>side||height>side)return Math.max(width,height);
    }
    return Math.max(width,height);
  }
  for(let depth=0;depth<=radius;depth++){
    const keys={depth,count:frontier.length,min_extent_exclusions:0,orientation_exclusions:0,
      oracle_nodes:0,unknown:0};
    const next=[];
    for(const encoded of frontier){
      const orders=decode(encoded),min=lower(...orders);
      if(min<=side){
        const z=orientByChains(labels,...orders,side,{tileKind:kind,cap,preferred:proposals});
        keys.oracle_nodes+=z.stats.nodes;
        if(z.status==="WITNESS")return {status:"WITNESS",orders,placement:z.witness,layers:[...layers,keys]};
        if(z.status==="UNKNOWN")keys.unknown++;else keys.orientation_exclusions++;
      }else keys.min_extent_exclusions++;
      if(depth===radius)continue;
      for(const order of orders)for(let j=1;j<n;j++){
        [order[j-1],order[j]]=[order[j],order[j-1]];
        const key=encode(...orders);
        if(!seen.has(key)){seen.add(key);next.push(key);}
        [order[j-1],order[j]]=[order[j],order[j-1]];
      }
    }
    layers.push(keys);frontier=next;
  }
  return {status:layers.some(l=>l.unknown)?"PARTIAL":"EXCLUDED_FIXED_ORDER_NEIGHBORHOOD",
    visited:seen.size,layers};
}
if(process.argv[1]===fileURLToPath(import.meta.url)){
  const [input,out,radiusText]=process.argv.slice(2),spec=JSON.parse(fs.readFileSync(input,"utf8"));
  const r=adjacentOrderSearch(spec.labels,spec.first,spec.second,spec.side,{
    radius:Number(radiusText??2),preferred:spec.preferred,tileKind:spec.tileKind??"oblong"});
  fs.writeFileSync(out,JSON.stringify(r,null,2)+"\n");
}
