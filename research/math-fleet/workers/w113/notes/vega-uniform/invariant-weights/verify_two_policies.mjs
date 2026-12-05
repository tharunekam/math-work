import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {dirname,resolve} from 'node:path';
import {fileURLToPath} from 'node:url';

function inspect(source,guard,transport,subdivision) {
  const must=(ok,why)=>{if(!ok)throw Error(why)};
  const digest=x=>createHash('sha256').update(x).digest('hex');
  must(digest(guard)==='680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b','wrong original graph');
  must(digest(transport)==='c551647ca899e6d2e89911b2c1fd73301c70fc53ef974f6f18830dcb1e585a63','wrong registered transport');
  const result=JSON.parse(subdivision);
  must(result.sharpMaximum==='3/160'&&result.tetrahedra.counts.A===530,'different original invariant theorem');
  const vertices=Array.from({length:13},(_,i)=>i),maskOf=xs=>xs.reduce((m,i)=>m|(1<<i),0);
  const rows=[...guard.match(/def rowMask[\s\S]+?\| _ => 0/)[0].matchAll(/\| (\d+) => (\d+)/g)]
    .map(([,i,k],j)=>{must(Number(i)===j,'original row order changed');return Number(k)});
  const edges=vertices.flatMap(i=>vertices.filter(j=>i<j&&(rows[i]&(1<<j))).map(j=>[i,j]));
  must(rows.length===13 && edges.length===28,'unexpected graph');
  const orbit=[];
  result.automorphisms.orbits.forEach((o,g)=>o.forEach(i=>{orbit[i]=g+1}));
  const cardinal=m=>vertices.filter(i=>m&(1<<i)).length;
  const links=(m,n)=>vertices.reduce((sum,i)=>sum+((m&(1<<i))?cardinal(rows[i]&n):0),0);
  const checkedCounts=[...source.matchAll(/links (\d+) (\d+)=(\d+)/g)];
  const cards=[...source.matchAll(/card (\d+)=(\d+)/g)];
  must(checkedCounts.length===25&&cards.length===7,'missing original native count proposition');
  for(const [,m,n,k] of checkedCounts)must(links(+m,+n)===+k,'inaccurate graph coefficient');
  for(const [,m,k] of cards)must(cardinal(+m)===+k,'inaccurate support weight');
  const parameters=['1','a','b','c','d'];
  const terms=(poly)=>Object.fromEntries([...poly].filter(([,v])=>v).sort(([a],[b])=>a.localeCompare(b)));
  function add(poly,i,j,x) {
    const p=Math.min(i,j),q=Math.max(i,j),key=parameters[p]+'*'+parameters[q];
    poly.set(key,(poly.get(key)||0)+x);
  }
  function direct(full,pivot,expected) {
    must(!(full&(1<<pivot)),'full pivot');
    const x=vertices.map(()=>parameters.map(()=>0));
    x[pivot][0]=1;
    for(const i of vertices)if(full&(1<<i)){
      x[i][orbit[i]]=2;x[pivot][orbit[i]]-=2;
    }
    const mass=parameters.map((_,k)=>x.reduce((t,v)=>t+v[k],0));
    must(JSON.stringify(mass)==='[1,0,0,0,0]','not half mass');
    const poly=new Map();
    for(const [i,j] of edges)for(let k=0;k<5;k++)for(let ell=0;ell<5;ell++)
      add(poly,k,ell,x[i][k]*x[j][ell]);
    const actual=terms(poly);
    for(const k of new Set([...Object.keys(actual),...Object.keys(expected)]))
      must((actual[k]||0)===(expected[k]||0),'wrong original cost monomial '+k);
    return {full_mask:full,free_pivot:pivot,full_vertices:vertices.filter(i=>full&(1<<i)),
            components:result.automorphisms.orbits.map(o=>maskOf(o)&full),
            pivot_mask:1<<pivot,doubled_residual_coefficients:x[pivot],four_times_unordered_cost:actual};
  }
  const P=direct(368,9,{'1*d':2,'c*d':-4,'d*d':-8});
  const Q=direct(428,10,{'1*d':2,'a*d':-4,'b*d':-4,'d*d':-8});
  must(source.includes('part 16 c + part 352 d + part 512 (residualP c d)'),'different first physical policy');
  must(source.includes('part 8 a + part 132 b + part 288 d + part 1024 (residualQ a b d)'),'different second physical policy');
  const averageResidual={};
  for(const s of [P,Q])for(const [key,value] of Object.entries(s.four_times_unordered_cost))
    averageResidual[key]=(averageResidual[key]||0)+(s===P?8:32)*value;
  averageResidual['d*d']+=192;averageResidual['1*d']-=48;
  const expected={'1*d':32,'a*d':-128,'b*d':-128,'c*d':-32,'d*d':-128};
  must(Object.keys(expected).every(key=>averageResidual[key]===expected[key]),'incorrect completed square');
  return {basis:parameters,original_invariant_commit:'6fd0d1c950bf1e29fba14a9bbbd3c34f18900b87',
          source_sha256:digest(source),registered_original_graph_sha256:digest(guard),
          registered_transport_source_sha256:digest(transport),parent_verdict_sha256:digest(subdivision),
          parent_two_policy_tetrahedra:530,cardinalities_checked:cards.length,ordered_graph_counts_checked:checkedCounts.length,
          P,Q,weighted_bound_residual_times_160:averageResidual,
          candidate_line_common_cost:'3/160',two_policy_joint_line_interval:['0','1/4'],
          status:'Lean source registered; finite coefficients independently replayed'};
}
const here=dirname(fileURLToPath(import.meta.url)),worker=resolve(here,'../../..');
const read=(path)=>readFileSync(path,'utf8');
const row=inspect(read(resolve(here,'InvariantTwoPolicies.lean')),read(resolve(worker,'notes/c00-sharpness/C00PrimitiveGuard.lean')),
  read(resolve(worker,'transport/Transport.lean')),read(resolve(here,'verdict.json')));
process.stdout.write(JSON.stringify(row,null,2)+'\n');
