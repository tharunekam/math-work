import {faceFacets} from './replay-price-faces.mjs';
import {pyramidRows} from './linear-price-hulls.mjs';
import {reflectSignedProof} from './reflect-signed-faces.mjs';

export function reflectPullingProof(donor,source,target,perm,sites,nb){
  const {V:A,rows:L}=source,{V:B,rows:R}=target;
  const lookup=new Map(B.map((v,i)=>[v.join(','),i]));
  const index=new Map();
  function to(i){
    if(!index.has(i)){
      const j=lookup.get(perm.map(k=>A[i][k]).join(','));
      if(j===undefined)throw Error('reflected ray absent from target');
      index.set(i,j);
    }
    return index.get(i);
  }
  function walk(n,F,P,G,Q) {
    const left=P.concat(F),right=Q.concat(G),image=new Set(left.map(to));
    if(image.size!==left.length||right.length!==left.length||right.some(j=>!image.has(j)))throw Error('different reflected face');
    if(n.pull===undefined){
      const D=left.map(i=>A[i]),W=right.map(i=>B[i]);
      const H=n.priceCut?pyramidRows(A,F,P,L,faceFacets):null,K=n.priceCut?pyramidRows(B,G,Q,R,faceFacets):null;
      return reflectSignedProof(D,W,n,H,K,perm,sites,nb);
    }
    const v=to(n.pull),src=faceFacets(A,L,F).filter(([j,f])=>!f.includes(n.pull)),tgt=faceFacets(B,R,G).filter(([j,f])=>!f.includes(v));
    if(src.length!==n.children.length||tgt.length!==src.length)throw Error('facet counts differ');
    const faces=src.map(([j,f],index)=>{
      if(n.children[index][0]!==j)throw Error('source order differs');
      return {f,ids:new Set(f.map(to)),child:n.children[index][1]};
    });
    const children=tgt.map(([j,g])=>{
      const matches=faces.filter(t=>t.f.length===g.length&&g.every(q=>t.ids.has(q)));
      if(matches.length!==1)throw Error('cannot identify unique reflected facet');
      const t=matches[0];return [j,walk(t.child,t.f,P.concat(n.pull),g,Q.concat(v))];
    });
    return {pull:v,children};
  }
  return walk(donor,source.F,source.P,target.F,target.P);
}
