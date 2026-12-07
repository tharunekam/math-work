function auditCliqueRecursion(){
  function rank(M,p){
    const n=M.length,a=M.map(row=>row.slice());let d=0;
    for(let j=0;j<n;j++){
      let i=d;while(i<n&&!a[i][j])i++;if(i===n)continue;
      [a[i],a[d]]=[a[d],a[i]];
      const b=a[d][j];
      for(let r=d+1;r<n;r++){const c=a[r][j];if(c)for(let s=j;s<n;s++)a[r][s]=(b*a[r][s]-c*a[d][s]+p*p)%p;}
      d++;
    }return d;
  }
  function weight(x){let z=0;while(x){x&=x-1;z++;}return z;}
  const output=[];
  for(const [p,last] of [[2,4],[3,3],[5,3]]){
    const table=[],group={p,dimensions:[],target_rank_compares:0,optimal_matrix_target_rank_instances:0,violating_optima:0};
    for(let n=0;n<=last;n++){
      const pairs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);
      const graphs=2**pairs.length,optimal=Array.from({length:graphs},()=>Array(n+1).fill(Infinity));
      const specs=[];
      for(let m=1;m<=n;m++){
        const g=n-m, oldPairs=[];
        let internal=0,cross=0;
        pairs.forEach(([i,j],t)=>{if(i>=g)internal|=1<<t;else if(j>=g)cross|=1<<t;else oldPairs.push(t);});
        for(let old=0;old<2**oldPairs.length;old++){
          let target=internal;oldPairs.forEach((index,j)=>{if(old>>j&1)target|=1<<index;});
          specs.push({m,g,old,target,cross,internal});
        }
      }
      const count=p**(n*n);
      // Store counts by rank, doubled-truth error masks and ordering-independent
      // orbit of the 0/1 pair constraints. Matrices are still enumerated individually.
      const types=new Map();
      for(let code=0;code<count;code++){
        let q=code;const M=Array.from({length:n},()=>Array(n).fill(0));
        for(let i=0;i<n;i++)for(let j=0;j<n;j++){M[i][j]=q%p;q=Math.floor(q/p);}
        const r=rank(M,p);let ok0=0,ok1=0;
        pairs.forEach(([i,j],l)=>{if(M[i][j]===0&&M[j][i]===0)ok0|=1<<l;if(M[i][j]===1&&M[j][i]===1)ok1|=1<<l;});
        const key=(r*graphs+ok0)*graphs+ok1;types.set(key,1+(types.get(key)||0));
      }
      function split(key){const ok1=key%graphs,x=(key-ok1)/graphs,ok0=x%graphs;return [(x-ok0)/graphs,ok0,ok1];}
      function errors(ok0,ok1,target){return (graphs-1)&(~(ok0&~target)&~(ok1&target));}
      for(const key of types.keys()){
        const [r,ok0,ok1]=split(key);
        for(let G=0;G<graphs;G++)optimal[G][r]=Math.min(optimal[G][r],weight(errors(ok0,ok1,G)));
      }
      for(const row of optimal)for(let r=1;r<=n;r++)row[r]=Math.min(row[r],row[r-1]);
      for(const {m,g,old,target,internal,cross} of specs)for(let r=0;r<=n;r++){
        const prior=table[g][old];
        const good=r===0?Infinity:prior[Math.min(r-1,g)];
        const discard=m*(m-1)/2+prior[Math.min(r,g)];
        if(Math.min(good,discard)!==optimal[target][r])throw Error('recurrence');
        group.target_rank_compares++;
        for(const [key,instances] of types){
          const [r0,z,o]=split(key);if(r0>r)continue;
          const mask=errors(z,o,target);if(weight(mask)!==optimal[target][r])continue;
          group.optimal_matrix_target_rank_instances+=instances;
          if((mask&cross)!==0||((mask&internal)!==0&&(mask&internal)!==internal))group.violating_optima+=instances;
        }
      }
      table.push(optimal);
      group.dimensions.push({n,matrices:count,types:types.size});
    }
    if(group.violating_optima)throw Error('equality');
    output.push(group);
  }
  return output;
}
console.log(JSON.stringify(auditCliqueRecursion(),null,2));
