import {faceFacets} from './replay-price-faces.mjs';
import {scaledPriceCone} from './schur-price-game.mjs';
import {solveSharpHull} from './sharp-price-hull.mjs';

export function frontierSummary(node) {
  if (node.terms) return {closed: 1, open: 0};
  if (node.pending) return {closed: 0, open: 1};
  const children = node.children ? node.children.map(pair => pair[1]) :
    node.bisect ? [node.left,node.right] : [node.positive,node.negative];
  return children.map(frontierSummary).reduce((a,b) => ({closed:a.closed+b.closed,open:a.open+b.open}), {closed:0,open:0});
}

// Each split is a genuine cone from an existing vertex to all opposite facets.
export function refineActualDomain(context, initial, options={}) {
  const {V,rows,adj,p} = context;
  const budget=options.budget??30, prefer=options.pivots??{}, depth=options.depth??2;
  let attempts=0;
  function pivot(F, key) {
    const all=faceFacets(V,rows,F);
    if(!all.length)return null;
    const sets=all.map(([j,f])=>[j,f,new Set(f)]);
    let best, bestCost=Infinity;
    for(const i of F) {
      if(prefer[key]!==undefined && i!==prefer[key])continue;
      const opposite=sets.filter(([,f,S])=>!S.has(i));
      if(!opposite.length)continue;
      const mass=V[i].reduce((s,x)=>s+x,0);
      const sharp=V[i].filter(x=>x>0).length===5&&V[i].every(x=>!x||5*x===mass);
      const cost=opposite.reduce((s,[j,f])=>s+f.length,0)+7.2*opposite.length+
        .25*Math.max(...opposite.map(([,f])=>f.length))+(sharp?1e7:0)+(opposite.length===1?1e6:0);
      if(cost<bestCost){bestCost=cost;best={i,opposite};}
    }
    if(prefer[key]!==undefined&&!best)throw Error('specified apex is outside the face');
    return best;
  }
  function rec(F,P,node,level,path) {
    if(node?.terms||node?.bisect||node?.priceCut)return node;
    if(options.only && path!==options.only && !options.only.startsWith(path+'/') && !path.startsWith(options.only+'/'))
      return node || {n:P.length+F.length,pending:'unverified frontier'};
    const W=P.concat(F).map(i=>V[i]);
    if(node?.pull!==undefined) {
      const fs=faceFacets(V,rows,F).filter(([,f])=>!f.includes(node.pull));
      if(fs.length!==node.children.length) throw Error('invalid existing coverage');
      return {...node,children:fs.map(([j,f],k)=>{
        if(node.children[k][0]!==j) throw Error('noncanonical child');
        return [j,rec(f,P.concat(node.pull),node.children[k][1],level+1,path+'/'+j)];
      })};
    }
    const pending={n:W.length,pending:'unverified frontier'};
    if(attempts>=budget)return pending;
    const cmp=options.forceSplit?.includes(path) || (level===0 && options.splitRoot);
    if(!cmp){
      attempts++;
      const proof=scaledPriceCone(adj,{sites:p.sites,vertices:W},{iters:options.iters??65,cap:options.palette??52,restarts:options.restarts??5,tight:true});
      if(proof.terms)return proof;
      if(W.length<=(options.sharpUnder??80) && (options.sharpDepth??2)>0) {
        const t=solveSharpHull(adj,p.sites,W,{depth:options.sharpDepth??2,iters:options.iters??65,palette:options.palette??52,restarts:options.restarts??5});
        if(frontierSummary(t).open===0)return t;
      }
    }
    if(level>=depth||F.length<=Math.max(1,12-P.length))return pending;
    const pick=pivot(F,path);
    if(!pick)return pending;
    return {pull:pick.i,children:pick.opposite.map(([j,f])=>[j,rec(f,P.concat(pick.i),null,level+1,path+'/'+j)])};
  }
  const tree=rec(context.F,context.P,initial,0,'');
  return {tree,attempts,summary:frontierSummary(tree)};
}
