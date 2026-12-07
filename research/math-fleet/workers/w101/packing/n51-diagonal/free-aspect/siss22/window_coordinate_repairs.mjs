// A sequence-pair packing is overlap-free but can protrude past the chosen
// square window. Fix all in-window oblongs except the optional released
// labels and let the exact cell checker place every removed or protruding tile.
export function windowRepairs(input,fill,extraLimit=1,nodeLimit=20000) {
  const {side,labels}=input,[right,top]=input.best.bestBox,full=input.best.bestLayout;
  const results={windows:0,sets:0,nodes:0,capped:0,fewestMoved:labels.length,witness:null};
  for(let oy=0;oy<=Math.max(0,top-side);oy++)for(let ox=0;ox<=Math.max(0,right-side);ox++){
    const poses=full.map(([k,x,y,w,h])=>[k,x-ox,y-oy,w,h]);
    const inside=poses.filter(([,x,y,w,h])=>x>=0&&y>=0&&x+w<=side&&y+h<=side);
    results.windows++;
    function release(start,indices) {
      const omitted=new Set(indices),fixed=inside.filter((_,j)=>!omitted.has(j)),kept=new Set(fixed.map(t=>t[0]));
      const remaining=labels.filter(k=>!kept.has(k)),r=fill(fixed,remaining,side,{cap:nodeLimit});
      results.sets++;results.nodes+=r.nodes;if(r.budget)results.capped++;
      results.fewestMoved=Math.min(results.fewestMoved,remaining.length);
      if(r.solutions.length){results.witness={origin:[ox,oy],released:indices.map(i=>inside[i][0]),
        tiles:fixed.concat(r.solutions[0])};return;}
      if(indices.length>=extraLimit)return;
      for(let i=start;i<inside.length&&!results.witness;i++)release(i+1,indices.concat(i));
    }
    release(0,[]);if(results.witness)return results;
  }
  return results;
}
