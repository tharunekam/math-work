function audit(){
  const assert=(b,msg)=>{if(!b)throw Error(msg)};
  const out={determinant_checks:0,nonzero_minors:0,three_family_checks:0,triangle_controls:0,star_controls:0,negative_union_checks:0,bipartite_graph_controls:0,rank_three_controls:0,rank_four_controls:0,high_zero_block_checks:0,opposite_row_cover_checks:0,rank_four_independent_zero_pair_controls:0};
  const perms=(a)=>a.length===0?[[]]:a.flatMap((x,i)=>perms(a.filter((_,j)=>i!==j)).map(p=>[x,...p]));
  const ps=perms([0,1,2,3]).map(p=>[p,(-1)**p.reduce((n,x,i)=>n+p.slice(i+1).filter(y=>y<x).length,0)]);
  const det4=M=>ps.reduce((n,[p,s])=>n+s*p.reduce((v,j,i)=>v*M[i][j],1),0);
  for(const a of [-1,0,1,2])for(const b of [-1,0,1,2])for(const c of [-1,0,1,2])for(const d of [-1,0,1,2])for(const e of [-1,0,1,2]){
    const M=[[0,0,a,b],[0,0,c,d],[a,c,0,e],[b,d,e,0]];
    assert(det4(M)===(a*d-b*c)**2,"principal determinant");out.determinant_checks++;if(a*d!==b*c)out.nonzero_minors++;
  }
  const bits=x=>{let n=0;while(x){x&=x-1;n++}return n};
  const edges=[];for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)edges.push((1<<i)|(1<<j));
  const families=[];for(let i=0;i<edges.length;i++)for(let j=i+1;j<edges.length;j++)for(let k=j+1;k<edges.length;k++)families.push([edges[i],edges[j],edges[k]]);
  const cross=(A,B)=>A.every(a=>B.every(b=>(a&b)!==0));
  const reps=[[3,5,6],[3,5,9],[3,6,12],[3,6,24],[3,12,48]];
  for(const A of reps){
    const compatible=families.filter(B=>cross(A,B));
    for(const B of compatible)for(const C of compatible)if(cross(B,C)){
      const occ=Array.from({length:8},(_,i)=>[...A,...B,...C].filter(e=>e&(1<<i)).length);
      assert(Math.max(...occ)>=6,"triple label bound");out.three_family_checks++;
      if(A===reps[0])out.triangle_controls++;if(A===reps[1])out.star_controls++;
    }
  }
  const unions=[...new Set(families.map(F=>F.reduce((a,b)=>a|b,0)))];
  for(const A of unions)for(const B of unions)if(!(A&B))for(const C of unions){
    assert(bits(A)>=3&&bits(B)>=3&&bits(C)>=3,"three distinct pairs require 3 labels");
    assert((A&C)||(B&C),"three disjoint triple families on 8 labels");out.negative_union_checks++;
  }
  // Real C4-free bipartite incidence controls for the kernel and row-cover
  // arguments, not full saturated square-order witnesses.
  function control(a,Q,mix){
    const n=Q.length*2*a,group=i=>Math.floor(i/(2*a)),sign=i=>i%(2*a)<a?1:-1;
    const E=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>sign(i)*sign(j)*Q[group(i)][group(j)]));
    let rows=[];
    for(let g=0;g<Q.length;g++)for(let i=0;i<a;i++)for(let j=0;j<a;j++)rows.push([2*a*g+i,2*a*g+a+j]);
    if(mix){const A=[0,a],B=[4*a,5*a];rows=rows.filter(r=>!(r[0]===A[0]&&r[1]===A[1])&&!(r[0]===B[0]&&r[1]===B[1]));rows.push([...A,...B]);}
    const count=Array(n).fill(0),seen=new Set();
    for(const row of rows){
      for(const i of row){count[i]++;for(let j=0;j<n;j++)assert(row.reduce((s,k)=>s+E[k][j],0)===0,"kernel");}
      for(let j=0;j<row.length;j++)for(let k=j+1;k<row.length;k++){
        const i=row[j],l=row[k],key=[i,l].sort((x,y)=>x-y).join(",");
        assert(!seen.has(key),"C4-free");seen.add(key);assert(E[i][l]===0,"zero block");out.high_zero_block_checks++;
        if(mix&&group(i)!==group(l)){
          const ri=E[i],rl=E[l];let independent=false;
          for(let x=0;x<n;x++)for(let y=x+1;y<n;y++)if(ri[x]*rl[y]!==ri[y]*rl[x])independent=true;
          assert(independent,"rank four independent zero rows");out.rank_four_independent_zero_pair_controls++;
        }
      }
    }
    for(let i=0;i<n;i++){
      assert(count[i]===a,"column degree");
      const opposite=new Set();
      for(const row of rows)if(row.includes(i)){
        const j=row.find(j=>group(j)===group(i)&&sign(j)!==sign(i));assert(j!==undefined,"opposite row");opposite.add(j);
      }
      assert(opposite.size===a,"distinct covering");out.opposite_row_cover_checks++;
    }
    out.bipartite_graph_controls++;
  }
  for(let a=1;a<=6;a++){
    control(a,[[0,1],[1,0]],false);
    for(const x of [-1,1])for(const y of [-1,1])for(const z of [-1,1]){
      control(a,[[0,x,y],[x,0,z],[y,z,0]],false);out.rank_three_controls++;
    }
    control(a,[[0,1,0,0],[1,0,0,0],[0,0,0,1],[0,0,1,0]],true);out.rank_four_controls++;
  }
  out.passed=true;return out;
}
console.log(JSON.stringify(audit(), null, 2));
