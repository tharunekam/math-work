import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';
const read=p=>readFileSync(new URL(p,import.meta.url));
const review=JSON.parse(read('./review.json'));
const data=Object.fromEntries(Object.entries(review.inputs).map(([file,pin])=>{
  const buf=read(file);
  assert.equal(buf.length,pin.bytes);
  assert.equal(createHash('sha256').update(buf).digest('hex'),pin.sha256);
  assert.equal(createHash('sha1').update('blob '+buf.length+'\0').update(buf).digest('hex'),pin.git_blob);
  return [file,JSON.parse(buf)];
}));
function verifyTransport(poly,tri,forms,certificate,original59,baseIndex) {
  const demand=(b,msg)=>{if(!b)throw Error(msg)};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const dot=(a,b)=>a.reduce((s,x,k)=>s+BigInt(x)*BigInt(b[k]),0n);
  const remaining=Object.keys(original59.witnesses).map(Number).filter(n=>![...baseIndex.proper_leaf_cone_roots,...baseIndex.direct_newly_completed,...baseIndex.additional_whole_root_certificates.flatMap(c=>c.roots)].includes(n)).sort((a,b)=>a-b);
  demand(eq(certificate.residual_roots,remaining)&&remaining.length===10&&baseIndex.total_computational_coverage===996,'frozen donor complement');
  const perm=certificate.automorphism;
  demand(perm.length===10 && perm.every((x,i)=>x>=0&&x<10&&perm[x]===i),'involution');
  const edges=poly.graphs.find(x=>x.key===poly.target).edges;
  const sameEdges=(a,b)=>a.every(([i,j])=>b.some(([u,v])=>(i===u&&j===v)||(i===v&&j===u)));
  demand(sameEdges(edges,edges.map(([a,b])=>[perm[a],perm[b]])),'preserves edges');
  demand(poly.constraints.every(row=>poly.constraints.some(s=>eq(s,perm.map(i=>row[i])))),'preserves heavy domain');
  let oriented=0, nonzero=0, nonpositive=0, singles=0, weighted=0;
  const ids=tri.simplices.map((cell,n)=>{
    const vs=cell.map(i=>poly.vertices[i]);
    demand(forms[n].length===10&&vs.length===10,'full-dimensional oriented simplex');
    forms[n].forEach((r,i)=>vs.forEach((v,j)=>{const b=dot(r,v);demand(i===j?b>0n:b===0n,'wrong oriented facet');oriented++;}));
    return vs;
  });
  const reported=certificate.certificates.map(({root})=>root);
  demand(remaining.length+996===1006&&new Set(reported).size===1&&reported.every(i=>remaining.includes(i)),'distinct additions');
  for (const {root,cuts} of certificate.certificates) {
    const p=ids[root].map(v=>perm.map(i=>v[i]));
    demand(cuts.length===remaining.length,'all open cells compared');
    for (const fs of forms) for (const r of fs) {
      demand(p.some(v=>dot(r,v)!==0n),'hyperplane contains transformed full cell');nonzero++;
    }
    for (let k=0;k<remaining.length;k++) {
      const code=cuts[k],terms=typeof code==='number'?[[code,'1']]:code;
      demand(terms.length>0&&terms.every(([f,w])=>Number.isInteger(f)&&f>=0&&f<10&&typeof w==='string'&&/^[1-9][0-9]*$/.test(w)),'positive dual support');
      if(terms.length===1) singles++; else weighted++;
      for(const v of p){
        const value=terms.reduce((s,[f,w])=>s+BigInt(w)*dot(forms[remaining[k]][f],v),0n);
        demand(value<=0n,'positive combination fails');nonpositive++;
      }
    }
  }
  return {frozen_whole_roots:996,frozen_complement:remaining.length,added:reported,oriented:oriented,nonzero_restrictions:nonzero,single_facet_cuts:singles,multi_facet_cuts:weighted,verified_combination_values:nonpositive};
}
const result=verifyTransport(data['../../polytope.json'],data['../../triangulation.json'],data['../../simplex-facet-forms.json'],data['./cuts.json'],data['../../symmetry-947/certificate.json'],data['./frozen-coverage.json']);
assert.deepEqual(result,review.independently_checked);
console.log(JSON.stringify(result,null,2));
