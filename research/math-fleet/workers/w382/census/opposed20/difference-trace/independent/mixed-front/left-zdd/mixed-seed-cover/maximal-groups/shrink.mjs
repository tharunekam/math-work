// Enumerate every submask of a selected common left premise which still
// certifies the two physical cuts. Open deletions carry an eligible positive
// footprint; the split test is monotone under adding held left sites.
export function shrinkSelected(bases,checker,footprints){
  const memo=new Map(),results=[];
  function test(w){let v=memo.get(w);if(v===undefined){v=checker.evaluate(w,-1);memo.set(w,v);}return v;}
  for(const base of bases){
    if(test(base)>=0)throw Error('input is not a closed seed');
    const bits=[];for(let i=0;i<45;i++)if(Math.floor(base/2**i)%2)bits.push(2**i);
    const passing=[],minimal=[];
    function visit(w,begin){
      passing.push(w);
      for(let j=begin;j<bits.length;j++)if(test(w-bits[j])<0)visit(w-bits[j],j+1);
    }
    visit(base,0);
    for(const w of passing){let isMin=true;const failures=[];
      for(const bit of bits)if(Math.floor(w/bit)%2){const row=test(w-bit);if(row<0){isMin=false;break;}failures.push([Math.log2(bit),footprints[row]]);}
      if(isMin)minimal.push({seed:w,weight:failures.length,witness_after_each_deletion:failures});
    }
    results.push({base,closed_submasks:passing.length,minimal});
  }
  return {evaluations:memo.size,results};
}
