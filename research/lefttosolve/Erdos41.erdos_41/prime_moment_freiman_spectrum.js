'use strict';
// Enumerate exact minimal balanced integral multiplicity weights for degrees 1 through maxDegree.
// Input translations remove the next-to-leading coefficient, and parameter dilations preserve weights.
function mod(x,p){return (x%p+p)%p;}
function balanced(residues,p){
  const values=[...residues].sort((a,b)=>b-a),total=values.reduce((s,x)=>s+x,0);
  if(total%p)throw Error('coefficient sum not zero');const negatives=total/p;
  return values.slice(negatives).reduce((s,x)=>s+x,0);
}
function inspect(p,maxDegree){
  const rows=[];
  for(let degree=1;degree<=maxDegree;degree++){
    const seen=new Set,rep=[];
    for(let a=1;a<p;a++)if(!seen.has(a)){
      rep.push(a);for(let u=1;u<p;u++)for(const sign of [-1,1])seen.add(mod(sign*a*u**degree,p));
    }
    let min=Infinity,best=null,tested=0;
    for(const a of rep)for(let v=0;v<p**Math.max(0,degree-1);v++){
      let coeff=Array(degree+1).fill(0),num=v;coeff[degree]=a;
      for(let j=0;j<degree-1;j++){coeff[j]=num%p;num=Math.floor(num/p);}
      const values=Array.from({length:p},(_,x)=>coeff.reduceRight((s,c)=>mod(s*x+c,p),0));
      const w=balanced(values,p);if(w<min){min=w;best=coeff}tested++;
    }
    if(degree===1&&min!==(p*p-1)/8)throw Error('affine exact spectrum mismatch');
    rows.push({degree,minimum_order:min,witness_coefficients:best,normalized_classes_tested:tested});
  }
  return {p,rows};
}
function run(){return [[11,3],[13,3],[17,4],[19,3],[23,3],[29,3],[31,3],[37,3],[41,3],[43,3],[53,2],[61,2],[73,2],[97,2]].map(x=>inspect(...x))}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));
