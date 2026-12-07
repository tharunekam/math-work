import {clipPoly} from './replay-positive-cones.mjs';
import {splitMid} from './sharp-price-hull.mjs';
import {transportSymmetry} from './price-vertex-symmetry.mjs';
export function reflectSignedProof(source,target,donor,sourceRows,targetRows,perm,sites,nb){
  const key=v=>perm.map(j=>v[j]).join(',');
  const apply=(W,H,r)=>{const out=clipPoly({sites,vertices:W},H,[r],6500).vertices;if(!out)throw Error('unable to reconstruct signed child');return out;};
  function walk(D,W,n,A,C){
    const lookup=new Map(W.map((q,i)=>[q.join(','),i]));
    const mapping=D.map(v=>lookup.get(key(v)));
    if(mapping.length!==W.length||mapping.some(i=>i===undefined)||new Set(mapping).size!==W.length) throw Error('source and target hulls differ');
    if(n.terms){
      const leaf=transportSymmetry(D,W,n,perm,nb);
      if(!leaf)throw Error('failed exact graph symmetry');
      return leaf;
    }
    if(n.priceCut){
      const lhs=n.priceCut,rhs=perm.map(j=>lhs[j]);
      const out={priceCut:rhs};
      for(const [side,t] of [['positive',1],['negative',-1]]){
        const r=lhs.map(z=>t*z),q=rhs.map(z=>t*z);
        out[side]=walk(apply(D,A,r),apply(W,C,q),n[side],A.concat([r]),C.concat([q]));
      }
      return out;
    }
    if(n.bisect){
      const ij=n.bisect.map(i=>mapping[i]),[L,R]=splitMid(D,...n.bisect),[X,Y]=splitMid(W,...ij);
      return {bisect:ij,left:walk(L,X,n.left,null,null),right:walk(R,Y,n.right,null,null)};
    }
    throw Error('expected a complete geometrically split donor');
  }
  return walk(source,target,donor,sourceRows,targetRows);
}
