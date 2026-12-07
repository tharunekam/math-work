const {makeSpanFilter}=require("./span_repair_filter.cjs");
const {makeCornerFilter}=require("../n48-28-196/corner_repair_filter.cjs");
const {prepareRepair,validate}=require("../n48-28-196/exact_local_repair.cjs");

// Partition vertex covers of the overlap graph into disjoint families. The
// left branch allows tile i to move; the right keeps i fixed and must move j.
// At the leaves, the rectangles outside 'removed' are pairwise disjoint.
function coverFamilies(tiles) {
  const pairs=[];
  for(let i=0;i<tiles.length;i++)for(let j=0;j<i;j++){
    const a=tiles[i],b=tiles[j];
    if(a.x<b.x+b.width&&b.x<a.x+a.width&&a.y<b.y+b.height&&b.y<a.y+a.height)
      pairs.push([a.k,b.k]);
  }
  const out=[];
  function split(removed,fixed){
    const edge=pairs.find(([i,j])=>!removed.has(i)&&!removed.has(j));
    if(!edge){out.push({removed:new Set(removed),fixed:new Set(fixed)});return;}
    const [i,j]=edge;
    if(!fixed.has(i)){removed.add(i);split(removed,fixed);removed.delete(i);}
    if(!fixed.has(j)){
      const wasFixed=fixed.has(i);fixed.add(i);removed.add(j);split(removed,fixed);
      removed.delete(j);if(!wasFixed)fixed.delete(i);
    }
  }
  split(new Set(),new Set());
  return {pairs,families:out};
}

function choose(n,k){
  if(k<0||k>n)return 0;
  let value=1;
  for(let j=1;j<=k;j++)value=Math.round(value*(n-j+1)/j);
  return value;
}

function exhaust(side,base,radius,options={}){
  const labels=base.map(p=>p.k),{pairs,families}=coverFamilies(base);
  const first=options.firstFamily??0,after=options.afterFamily??families.length;
  if(!Number.isInteger(first)||!Number.isInteger(after)||first<0||after>families.length||first>after)
    throw Error("Invalid half-open family range");
  let checked=0,cornerRejected=0,spanRejected=0,geometries=0,nodes=0,expected=0,best=null;
  for(const family of families.slice(first,after)){
    const {removed,fixed}=family,needed=radius-removed.size;
    const eligible=labels.filter(k=>!removed.has(k)&&!fixed.has(k));
    if(needed<0||needed>eligible.length)continue;
    expected+=choose(eligible.length,needed);
    const pieces=base.filter(p=>!removed.has(p.k));
    const solve=prepareRepair(side,labels,pieces,{dynamicCorners:options.dynamicCorners!==false,preferred:base});
    const filter=options.corner===false?null:makeCornerFilter({side,tiles:labels,pieces});
    const spans=options.spans===false?null:makeSpanFilter(side,labels,pieces);
    const extra=new Set();
    function visit(start,left){
      if(left===0){
        checked++;
        if(filter&&!filter.permits(extra)){cornerRejected++;return false;}
        if(spans&&!spans(extra)){spanRejected++;return false;}
        geometries++;
        const result=solve(extra);nodes+=result.nodes;
        if(result.witness){
          validate(side,labels,result.witness);
          best={removed:[...removed,...extra],witness:result.witness};
        }
        return Boolean(best);
      }
      for(let j=start;j<=eligible.length-left;j++){
        extra.add(eligible[j]);
        if(visit(j+1,left-1))return true;
        extra.delete(eligible[j]);
      }
      return false;
    }
    if(visit(0,needed))break;
  }
  if(!best&&expected!==checked)throw Error("Overlapping or incomplete family enumeration");
  return {side,radius,total_subsets:choose(labels.length,radius),overlap_edges:pairs,
    vertex_cover_families:families.length,expected_vertex_covers:expected,
    first_family:first,after_family:after,checked_covers:checked,corner_rejections:cornerRejected,span_rejections:spanRejected,
    exact_geometries:geometries,geometry_nodes:nodes,exhausted:!best,best};
}

function readTable(text){
  return text.trim().split(/\r?\n/).map(row=>{
    const [k,x,y,width,height]=row.trim().split(/\s+/).map(Number);
    return {k,x,y,width,height};
  });
}
module.exports={exhaust,coverFamilies,readTable};
if(require.main===module){
  const {readFileSync}=require("node:fs");
  const [file,side,radius,first,after]=process.argv.slice(2);
  const options={};
  if(first!==undefined)options.firstFamily=Number(first);
  if(after!==undefined)options.afterFamily=Number(after);
  console.log(JSON.stringify(exhaust(Number(side),readTable(readFileSync(file,"utf8")),Number(radius),options)));
}
