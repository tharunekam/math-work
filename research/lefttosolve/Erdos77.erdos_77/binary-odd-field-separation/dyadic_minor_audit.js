function auditWalshMinors(){
  function weight(x){let t=0;while(x){t++;x&=x-1;}return t;}
  function selected(rows,dimension){
    if(!dimension)return rows.slice();
    const bit=2**(dimension-1), low=new Set(), high=new Set();
    for(const x of rows) (x&bit?high:low).add(x&(bit-1));
    const union=Array.from(new Set([...low,...high])).sort((a,b)=>a-b);
    const overlap=Array.from(low).filter(x=>high.has(x)).sort((a,b)=>a-b);
    return selected(union,dimension-1).concat(selected(overlap,dimension-1).map(x=>x+bit));
  }
  function determinant(A){
    const n=A.length;if(!n)return 1n;const m=A.map(r=>r.map(BigInt));let sign=1n,prev=1n;
    for(let i=0;i<n-1;i++){
      let s=i;while(s<n&&m[s][i]===0n)s++;
      if(s===n)return 0n;
      if(s!==i){[m[i],m[s]]=[m[s],m[i]];sign=-sign;}
      const pivot=m[i][i];
      for(let j=i+1;j<n;j++)for(let k=i+1;k<n;k++){
        const value=m[j][k]*pivot-m[j][i]*m[i][k];
        if(value%prev!==0n)throw Error('inexact Bareiss division');
        m[j][k]=value/prev;
      }
      prev=pivot;
    }
    return sign*m[n-1][n-1];
  }
  function check(ok,why){if(!ok)throw Error(why);}
  function walsh(a,j){return weight(a&j)%2?-1:1;}
  function abs(x){return x<0n?-x:x;}
  const totals={exhaustive_by_dimension:[],sampled_by_dimension:[],factorization_entries:0,integer_determinants:0,denominator_bounds:0};
  function validate(X,d){
    const D=selected(X,d), DD=new Set(D);
    check(D.length===X.length && DD.size===D.length,'size');
    const E=X.map(x=>D.map(s=>((x&s)===s?1:0)));
    const H=X.map(x=>D.map(s=>walsh(x,s)));
    for(let j=0;j<D.length;j++){
      const s=D[j];
      for(let z=s;;z=(z-1)&s){check(DD.has(z),'subset closure');if(z===0)break;}
      for(let i=0;i<X.length;i++){
        let sum=0;
        for(let k=0;k<D.length;k++)if((D[k]&s)===D[k])sum+=E[i][k]*((-2)**weight(D[k]));
        check(sum===H[i][j],'integer factorization');
        totals.factorization_entries++;
      }
    }
    check(abs(determinant(E))===1n,'left unimodular');
    check(abs(determinant(H))===(1n<<BigInt(D.reduce((v,x)=>v+weight(x),0))),'Walsh determinant');
    totals.integer_determinants+=2;
    if(X.length){check(2**Math.max(...D.map(weight))<=X.length,'inverse denominator');totals.denominator_bounds++;}
  }
  for(let d=0;d<=4;d++){
    const n=2**d,lim=2**n;
    for(let mask=0;mask<lim;mask++){
      const X=[];for(let i=0;i<n;i++)if((mask>>>i)&1)X.push(i);
      validate(X,d);
    }
    totals.exhaustive_by_dimension.push(lim);
  }
  let seed=0xe17a2026;
  function next(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;}
  for(let d=5;d<=9;d++){
    const n=2**d;
    for(let j=0;j<40;j++){
      const X=Array.from({length:n},(_,i)=>i);
      for(let t=0;t<24;t++){const k=t+next()%(n-t);[X[t],X[k]]=[X[k],X[t]];}
      validate(X.slice(0,1+j%24),d);
    }
    totals.sampled_by_dimension.push(40);
  }
  const X=[0,1,2,7],chosen=selected(X,3);
  const example={selected:chosen,selected_abs_det:Number(abs(determinant(X.map(x=>chosen.map(y=>walsh(x,y)))))),coordinate_abs_det:Number(abs(determinant(X.map(x=>[0,1,2,4].map(y=>walsh(x,y))))))};
  check(example.selected_abs_det===16&&example.coordinate_abs_det===8,'AND example');
  return {totals,example};
}
console.log(JSON.stringify(auditWalshMinors(), null, 2));
