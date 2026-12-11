function audit(){
  const assert=(x,m)=>{if(!x)throw Error(m)};
  const result={column_vector_checks:0,maximal_four_support:0,incidence_controls:0,local_column_checks:0,positive_mass_two:0,four_nonzero_columns:0,zero_block_pair_checks:0,local_rank_checks:0,heavy_cover_checks:0};
  for(let n=1;n<=8;n++){
    const count=4**n;
    for(let code=0;code<count;code++){
      let x=code, v=[];for(let i=0;i<n;i++){v.push(x%4-1);x=Math.floor(x/4)}
      let p=v.reduce((s,u)=>s+Math.max(0,u),0);
      if(v.reduce((s,u)=>s+u,0)!==0||p>2)continue;
      const z=v.filter(u=>u!==0).length;assert(z<=4,"column support");result.column_vector_checks++;if(z===4)result.maximal_four_support++;
    }
  }
  function control(Q,a,mix){
    const n=Q.length*2*a,g=i=>Math.floor(i/(2*a)),s=i=>i%(2*a)<a?1:-1;
    const labels=Array.from({length:n},()=>[]);let next=0;
    for(let i=0;i<Q.length;i++)for(let j=i+1;j<Q.length;j++)if(Q[i][j])for(const sign of [-1,1]){
      let b=next++;for(let k=0;k<n;k++)if(g(k)===i&&s(k)===sign||g(k)===j&&s(k)===sign*Q[i][j])labels[k].push(b);
    }
    for(let k=0;k<n;k++){while(labels[k].length<2)labels[k].push(next++);assert(labels[k].length===2,"two labels");}
    const E=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>s(i)*s(j)*Q[g(i)][g(j)]));
    const L=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?0:labels[i].filter(b=>labels[j].includes(b)).length-E[i][j]));
    assert(L.every(row=>row.every(x=>x===0||x===1)),"binary leave block");
    let rows=[];
    for(let k=0;k<Q.length;k++)for(let i=0;i<a;i++)for(let j=0;j<a;j++)rows.push([2*a*k+i,2*a*k+a+j]);
    if(mix){let [u,v]=mix.map(i=>[2*a*i,2*a*i+a]);rows=rows.filter(r=>r.join()!=u.join()&&r.join()!=v.join());rows.push([...u,...v]);}
    const pairs=new Set();
    for(const T of rows){
      for(let i=0;i<T.length;i++)for(let j=i+1;j<T.length;j++){
        const p=[T[i],T[j]].sort((x,y)=>x-y).join();assert(!pairs.has(p),"no repeated pair in actual incidence graph");pairs.add(p);
        assert(E[T[i]][T[j]]===0&&L[T[i]][T[j]]===0&&labels[T[i]].every(b=>!labels[T[j]].includes(b)),"disjoint labels in zero block");result.zero_block_pair_checks++;
      }
      const cols=[];
      for(let j=0;j<n;j++){
        const v=T.map(i=>E[i][j]),p=v.reduce((t,x)=>t+Math.max(x,0),0),q=v.filter(x=>x!==0).length;
        assert(v.reduce((t,x)=>t+x,0)===0&&p<=2&&q<=4,"column support in genuine bipartite graph");result.local_column_checks++;if(p===2)result.positive_mass_two++;if(q===4)result.four_nonzero_columns++;
        cols.push(v);
      }
      const nonzero=T.filter(i=>E[i].some(x=>x!==0)).length;
      const r=new Set(T.map(g)).size; // groups in mixed example independent, otherwise one
      assert(nonzero<=4*r,"basis support bound");result.local_rank_checks++;
    }
    result.incidence_controls++;
  }
  for(let a=1;a<=6;a++)control([[0,1],[1,0]],a,null);
  control([[0,1,1],[1,0,1],[1,1,0]],1,null);
  control([[0,0,1,1],[0,0,1,-1],[1,1,0,0],[1,-1,0,0]],1,[0,1]);
  for(let a=1;a<=1000;a++)for(let w=1;w<=10;w++){
    const D=2*a+1,h=Math.ceil((a+2)/2),s=4*w*D;
    assert(Math.floor(2*s/h)<32*w,"heavy cover count");result.heavy_cover_checks++;
  }
  result.passed=true;return result;
}
console.log(JSON.stringify(audit(),null,2));
