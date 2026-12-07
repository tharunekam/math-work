function replayHistories() {
  const primes=[3,5,7,11,13,17,19,23,29,31];
  const min=(a,b)=>a<b?a:b;
  const factorial=(a,b)=>{let r=1n;for(let i=0;i<b;i++)r=r*BigInt(a-i)/BigInt(i+1);return r;};
  let cases=0,histories=0,bounds=0,strict=0;
  const examples=[];
  for(const L of [3,4,5,6,8,10,13,15]){
    for(const x of [11,17,23,31]){
      if(x<=L)continue;
      for(let k=0;k<Math.ceil((L+1)/2);k++){
        for(let n=1;n<=Math.ceil((L+1)/2)-k;n++){
          const ds=primes.filter(p=>p>L&&p<=x).map(p=>p-k);
          if(!ds.length)continue;
          const den=ds.reduce((a,d)=>a*BigInt(d),1n);
          const common=den**BigInt(n);
          const rescale=den**BigInt(n-1);
          const hist=Array(n+1).fill(0n);
          let overlap=0n,qTieFree=0n;
          function visit(i,j,pn,qn){
            if(i===ds.length){
              hist[j]+=pn; overlap+=min(pn*rescale,qn); qTieFree+=qn;
              histories++; return;
            }
            const d=BigInt(ds[i]),jj=BigInt(j),pad=d**BigInt(n-j);
            visit(i+1,j,pn*(d-jj),qn*pad*(d-1n)**jj);
            if(j>0)visit(i+1,j-1,pn*jj,qn*pad*jj*(d-1n)**(jj-1n));
          }
          visit(0,n,1n,1n);
          if(hist.reduce((a,z)=>a+z,0n)!==den)throw Error('not normalized');
          const an=ds.reduce((a,d)=>a*BigInt(d-1),1n);
          let endOverlap=0n;
          for(let j=0;j<=n;j++){
            const iid=factorial(n,j)*an**BigInt(j)*(den-an)**BigInt(n-j);
            endOverlap+=min(hist[j]*rescale,iid);
          }
          const fine=common-overlap,end=common-endOverlap,ties=common-qTieFree;
          if(fine<ties||fine<end||end*BigInt(ds[0]-1)>common*BigInt(n-1))
            throw Error(JSON.stringify({L,x,k,n}));
          if(fine>end)strict++;
          cases++;bounds+=3;
          if(L===10&&x===31&&k===1&&n===4)
            examples.push({L,x,k,n,denominator:String(common),
              prime_history_TV_numerator:String(fine),terminal_vector_TV_numerator:String(end),
              iid_tie_event_numerator:String(ties)});
        }
      }
    }
  }
  return {parameter_choices:cases,aggregated_true_death_trajectories:histories,
    exact_integer_comparisons:bounds,strict_fine_over_terminal_cases:strict,examples};
}
console.log(JSON.stringify(replayHistories(),null,2));
