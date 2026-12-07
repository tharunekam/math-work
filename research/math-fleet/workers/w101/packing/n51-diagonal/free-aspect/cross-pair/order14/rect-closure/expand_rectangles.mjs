// Expand physically realizable rectangles using only certified, strictly descending substitutions.
export function expandRectangles(rows,context,known) {
 const groups=new Map, fixed=(1n<<52n)-1n;
 for (const row of rows) {const [u,v,h]=row,k=u+","+v;if(!groups.has(k))groups.set(k,new Map);groups.get(k).set(h,row);}
 const out=[];let visited=0, lowForms=0;
 for(const [shape,dict] of groups) {
   const keys=Array.from(dict.keys(),h=>BigInt("0x"+h)),r=context.expand(keys,fixed,context.bounds.eligible,context.bounds.possible);visited+=r.visited;lowForms+=r.positive.length;
   for(const m of r.positive) {const h=m.toString(16),k=shape+","+h;if(known.has(k))continue;known.add(k);const recipe=r.recipe(m);if(recipe.replacements.length===0)throw Error("Unindexed raw original "+shape+" "+h);
     const root=dict.get(recipe.root);if(!root)throw Error("Missing parent");out.push([root[0],root[1],h,recipe.root,recipe.replacements]);}
 }
 return {out,visited,lowForms,shapes:groups.size};
}
