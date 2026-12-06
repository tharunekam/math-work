import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';

/* Check the parallel-fibre obstruction on the immutable initial specimen and the
   exact degrees of all scalar components on all classified vector-host tables. */
export function degreeCensus(initial, templates) {
  const mod=x=>((x%3)+3)%3;
  const coordinates=(x,n)=>Array.from({length:n},(_,j)=>Math.floor(x/3**j)%3);
  const value=xs=>xs.reduce((n,x,i)=>n+mod(x)*3**i,0);
  const plus=(a,b,n,sgn=1)=>value(coordinates(a,n).map((x,i)=>x+sgn*coordinates(b,n)[i]));
  const neg=(x,n)=>plus(0,x,n,-1), rep=(x,n)=>Math.min(x,neg(x,n));
  const dot=(u,v)=>mod(u.reduce((s,x,i)=>s+x*v[i],0));
  function rank(M) {
    const a=M.map(x=>x.slice());let k=0,det=1;const pivots=[];
    for(let j=0;j<a[0].length&&k<a.length;j++){
      let i=k;while(i<a.length&&a[i][j]===0)i++;if(i===a.length)continue;
      if(k!==i){[a[k],a[i]]=[a[i],a[k]];det=mod(-det);}
      const u=a[k][j];det=mod(det*u);a[k]=a[k].map(x=>mod(x*u));pivots.push(j);
      for(let r=0;r<a.length;r++)if(r!==k){const b=a[r][j];a[r]=a[r].map((v,c)=>mod(v-b*a[k][c]));}
      k++;
    }
    return {rank:k,determinant:M.length===M[0].length&&k===M.length?det:null,reduced:a,pivots};
  }
  const native=new Map(initial),starts=[3,9,15,27,33,45,81,99];
  const fibre=starts.map(d=>{
    const xs=[d,d+1,d+2],ys=xs.map(x=>native.get(x));
    if(ys.some(y=>y===undefined))throw Error('missing original signed label');
    if(plus(d,1,7)!==xs[1]||plus(d,1,7,-1)!==xs[2])throw Error('not a vertical fibre');
    return {points:xs,outputs:ys,total:ys.reduce((a,b)=>plus(a,b,7),0)};
  });
  const diffs=fibre.slice(1).map(f=>coordinates(plus(f.total,fibre[0].total,7,-1),7));
  const info=rank(diffs);if(info.rank!==7)throw Error('nonspanning difference family');
  const id=diffs.map((row,i)=>[...row,...row.map((_,j)=>Number(i===j))]);const inverse=rank(id).reduced.map(row=>row.slice(7));
  for(let i=0;i<7;i++)for(let j=0;j<7;j++)if(mod(inverse[i].reduce((s,x,k)=>s+x*diffs[k][j],0))!==Number(i===j))throw Error('incorrect inverse');
  let compatible=0;for(let u=0;u<2187;u++){const L=coordinates(u,7),values=fibre.map(c=>dot(L,coordinates(c.total,7)));if(values.every(x=>x===values[0]))compatible++;}
  if(compatible!==1)throw Error('unexpected scalar compatible on eight fibres');
  const feature=(d,t)=>{const x=coordinates(d,7),a=[1];for(let i=0;i<7;i++)for(let j=i;j<7;j++)a.push(mod(x[i]*x[j]));return [...a,...coordinates(t,7)];};
  const rows=initial.map(([d,t])=>feature(d,t));const matrixRanks=[rank(rows.map(r=>r.slice(0,29))).rank,rank(rows).rank];
  if(matrixRanks[0]!==29||matrixRanks[1]!==36)throw Error('109-label rank witness');
  const degrees={},quartics={},scalarNonzero=0;
  let exact=0, holeBasis=0, directedCycles=0;
  for(const tpl of templates){
    const D=new Map(tpl),signed=[...new Set(tpl.map(x=>x[1]).filter(Boolean))];
    if(signed.length!==3||rank(signed.map(x=>coordinates(x,3))).rank!==3)throw Error('hole directions are not independent');
    holeBasis++;
    let here=signed[0];const cycle=new Set;
    for(let i=0;i<3;i++){cycle.add(here);here=D.get(rep(here,3));}
    if(cycle.size!==3||here!==signed[0])throw Error('wrong signed hole cycle');
    directedCycles++;
    const coeff=Array.from({length:27},(_,x)=>coordinates(x===0?0:D.get(rep(x,3)),3));
    for(const step of [1,3,9])for(let base=0;base<27;base++)if(Math.floor(base/step)%3===0){
      const [p,q,r]=[coeff[base],coeff[base+step],coeff[base+2*step]];
      coeff[base+step]=q.map((x,j)=>mod(2*(x-r[j])));
      coeff[base+2*step]=q.map((x,j)=>mod(2*(x+r[j])-p[j]));
    }
    const deg=Array.from({length:27},(_,k)=>coordinates(k,3).reduce((a,b)=>a+b,0));
    const quarticRank=rank(coeff.filter((_,k)=>deg[k]===4)).rank;quartics[quarticRank]=(quartics[quarticRank]||0)+1;
    if(coeff.some((r,k)=>(deg[k]===6||deg[k]%2)&&r.some(Boolean)))throw Error('unwanted top or odd monomial');
    for(let mask=1;mask<27;mask++){
      const l=coordinates(mask,3);let highest=-1;
      for(let k=0;k<27;k++)if(dot(l,coeff[k]))highest=Math.max(highest,deg[k]);
      degrees[highest]=(degrees[highest]||0)+1;if(highest!==4)throw Error('unexpected scalar degree');exact++;
    }
  }
  if(templates.length!==3744||exact!==97344)throw Error('incomplete native template domain');
  return {specimen:323,original_signs:initial.length,explicit_fibres:fibre,output_difference_basis:diffs,determinant_mod3:info.determinant,
    inverse_mod3:inverse,scalar_functionals_tested_in_seven_dimensions:2187,scalar_functionals_with_constant_parallel_fibre_sum:compatible,
    affine_quadratic_feature_rank:matrixRanks[0],augmented_output_rank:matrixRanks[1],
    local_signed_models:templates.length,independent_hole_bases:holeBasis,directed_three_cycles:directedCycles,quartic_coefficient_rank_histogram:quartics,
    nonzero_local_scalar_components_by_degree:degrees};
}

if(process.argv[1]&&new URL(import.meta.url).href===pathToFileURL(resolve(process.argv[1])).href){
 const [catalogueFile,nativeSource,enumerationSource]=process.argv.slice(2);
 const {sampleNativeData}=await import(pathToFileURL(resolve(nativeSource)));
 const {coordinates,enumeratePG2Templates}=await import(pathToFileURL(resolve(enumerationSource)));
 const catalogue=JSON.parse(readFileSync(catalogueFile,'utf8')).coordinate_catalogue;
 const geometry=sampleNativeData(catalogue,[]);const initial=[[1,0],...geometry.initial.flatMap(h=>h.axes.map(x=>[x,h.t]))];
 console.log(JSON.stringify(degreeCensus(initial,enumeratePG2Templates(coordinates()).templates),null,2));
}
