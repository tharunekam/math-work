import {anyPrefixPartition} from "../../siss/any_high_prefix.mjs";
import {cliqueSquareTails} from "../../siss/clique_square_tails.mjs";
import {indexSeedClosure} from "../../siss/index_high_prefix_seeds.mjs";
import {prepareRestrictedClosure} from "../../siss/prepared_geometric_rules.mjs";
import {geometricDescendantBounds} from "../../siss22-high/geometric_descendant_bounds.mjs";

/** Test each verified anchor and all its physical descendants in the chosen
 * interval. A capped search records a partial outcome. Exact-area tails
 * produce new placement problems with entirely specified inventories. */
export function positiveWindmillPrefixes({history,extras,rules,boards,minimum,maximum,anchorCap=52}) {
 const full=(1n<<BigInt(maximum))-1n, low=(1n<<BigInt(anchorCap))-1n;
 const index=indexSeedClosure(history,[...extras,...boards],rules);
 const initialBounds=geometricDescendantBounds(rules,full);
 const eligible=index.filter(full).survivors.filter(initialBounds.possible);
 const smaller=indexSeedClosure(eligible,[],initialBounds.retained);
 const start=prepareRestrictedClosure(rules.filter(r=>r[0]<=anchorCap));
 const anchors=start(boards.map(h=>BigInt("0x"+h)),low,low);
 const targets=[],seen=new Set(),stats={},rows=[];
 for(const m of anchors.positive){
   const allowed=full^m,bounds=geometricDescendantBounds(initialBounds.retained,allowed);
   const roots=smaller.filter(allowed).survivors.filter(bounds.possible);
   const family=prepareRestrictedClosure(bounds.retained)(roots,allowed,bounds.eligible,bounds.possible);
   const positive=family.positive.sort((a,b)=>a<b?-1:a>b?1:0);
   const exact=anyPrefixPartition(positive,m,minimum,maximum,30000000);
   const h=m.toString(16),r={anchor:h,positive:positive.length,full:exact};
   if(exact.status==="witness")r.recipes=exact.chosen.map(v=>family.recipe(BigInt("0x"+v)));
   stats[exact.status]=(stats[exact.status]??0)+1;
   if(maximum>96){r.clique={skipped:"clique implementation supports labels through 96"};}
   else if(positive.length>6000){r.clique={skipped:"over 6000 compatible boards"};}
   else{
     const available=new Set(positive);
     const result=cliqueSquareTails({lookup:b=>available.has(b)||undefined},
       {nrows:positive.length,value:i=>positive[i]},h,maximum,34,500000,minimum);
     r.clique={nodes:result.nodes,limited:result.limited};
     for(const tail of result.found){if(tail.n<minimum)continue;const key=tail.n+"/"+tail.remaining;if(seen.has(key))continue;
       seen.add(key);tail.anchorRecipe=anchors.recipe(m);
       tail.otherRecipes=tail.otherBoards.map(x=>family.recipe(BigInt("0x"+x)));targets.push(tail);}
   }
   rows.push(r);
 }
 return {knownRaw:index.counts,fullRange:[minimum,maximum],sourceBoards:boards.length,
   derivedAnchors:anchors.positive.length,stats,rows,targets};
}
