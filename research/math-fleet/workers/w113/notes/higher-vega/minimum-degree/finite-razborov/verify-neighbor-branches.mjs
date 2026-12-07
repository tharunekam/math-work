import {readFileSync} from 'node:fs';
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
function certificate(graph,data) {
  const S=[385,770,548,104,208];
  const legal=Array.from({length:2048},(_,i)=>i).filter(m=>graph.edges.every(([i,j])=>!(m>>i&1&&m>>j&1)));
  const sum=z=>z.reduce((a,b)=>a+b,0);
  const assert=(b,m)=>{if(!b)throw Error(m);};
  const out=[];
  const expected=[[19,56],[20,59],[1,3],[1,3]];
  for (const [k,c] of data.cases.entries()) {
    const T=c.directions.map(i=>S[i]);
    const maxima=[], boundary=[];
    let branchCount=0,termCount=0;
    function walk(t,ex,yes){
      if('i' in t) {
        const {i,a}=t;
        assert(Number.isSafeInteger(i)&&i>=0&&i<T.length&&legal.includes(a)&&!(T[i]&a),'admissible neighbor branch');
        assert(!ex[i].includes(a)&&!yes.some(([j,b])=>i===j&&a===b),'fresh binary question');
        branchCount++;
        walk(t.no,ex.map((n,j)=>j===i?n.concat([a]):n),yes);
        walk(t.yes,ex,yes.concat([[i,a]]));
        return;
      }
      const v=t.coefficients;
      assert(v.length===11+T.length+yes.length&&v.every(z=>Number.isSafeInteger(z)&&z>=0)&&sum(v)>0,'integer multipliers');
      const score=m=>{
        const free=T.map((s,i)=>!(s&m)&&!ex[i].includes(m));
        const twice=graph.R.map((_,i)=>2*((m>>i)&1))
          .concat(free.map(x=>2*Number(x)),yes.map(([i,a])=>Number(free[i]||!(a&m))));
        return sum(twice.map((a,i)=>a*v[i]));
      };
      const den=2*sum(v), values=legal.map(score), num=Math.max(...values);
      assert(den*t.cap[0]===num*t.cap[1],'exact leaf maximum');
      assert(num*expected[k][1]<=den*expected[k][0],'physical upper bound');
      const hard=[417,834,676,360,720];
      const witness_losses=c.directions.map(i=>[num-score(S[i]),num-score(hard[i])]);
      if(3*num===den && k===3) assert(witness_losses.some(pair=>Math.min(...pair)>0),'four-direction closed exclusion');
      if(num*expected[k][1]===den*expected[k][0]&&k<2) assert(witness_losses.every(pair=>pair[0]>0),'soft equality exclusion');
      boundary.push(witness_losses);
      maxima.push(t.cap);termCount++;
    }
    walk(c.tree,T.map(()=>[]),[]);
    assert(maxima.some(([a,b])=>a*expected[k][1]===b*expected[k][0]),'attained certified leaf value');
    assert(termCount===branchCount+1&&termCount===c.leaves,'exhaustive binary tree');
    out.push({directions:c.directions,upper:expected[k],branches:branchCount,leaves:termCount,profile_inequalities:legal.length*termCount,leaf_caps:maxima,losses_on_direction_types:boundary});
  }
  assert(JSON.stringify(data.cases.map(c=>c.directions))===JSON.stringify([[0,2],[0,1,2],[0,1,3],[0,1,2,3]]),'case registration');
  return{schema:data.schema,trianglefree_neighbor_degree_certificates:out,total_leaf_comparisons:sum(out.map(t=>t.profile_inequalities))};
}
const original=read('./verified-jin.json');
console.log(JSON.stringify(certificate(original.data??original,read('./neighbor-branch-trees.json')),null,2));
