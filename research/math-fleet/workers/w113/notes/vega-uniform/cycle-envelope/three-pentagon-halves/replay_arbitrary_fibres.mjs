import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function test(classesSource, graphSource) {
  const records=[...classesSource.split('def maximal : List Record := [')[1].split(']')[0]
    .matchAll(/\((\d+),(\d+)\)/g)].map(m=>[+m[1],+m[2]]);
  const edges=[...graphSource.split('theorem exact_edges')[0].matchAll(/\((\d+),(\d+)\)/g)]
    .map(m=>[+m[1],+m[2]]);
  const require = (test, message) => { if (!test) throw new Error(message); };
  require(records.length === 42 && edges.length === 56, 'authentic matrix sizes');
  const V=Array.from({length:13},(_,i)=>i), C=[0,1,2,3,4];
  const sum=x=>x.reduce((s,v)=>s+v,0), gcd=(a,b)=>b===0?a:gcd(b,a%b);
  const q5=y=>2*sum(C.map(i=>y[i]*y[(i+1)%5]));
  const q13=x=>sum(edges.map(([i,j])=>x[i]*x[j]));
  const ticks={records:0,capacity_scenarios:0,unequal_class_scenarios:0,zero_class_scenarios:0,
    original_integer_halves:0,quotient_integer_halves:0,exact_proportional_lifts:0,
    nonintegral_proportional_lifts:0, distinct_energy_comparisons:0};
  function visit(capacity,callback) {
    const target=sum(capacity)/2, current=capacity.map(()=>0);
    require(Number.isInteger(target), 'integer half target');
    const remaining=capacity.map((_,i)=>sum(capacity.slice(i)));
    function loop(i,need) {
      if(i===capacity.length){ if(need===0)callback(current); return; }
      if(need>remaining[i])return;
      const max=Math.min(capacity[i],need);
      for(let j=0;j<=max;j++){current[i]=j;loop(i+1,need-j);}
    }
    loop(0,target);
  }
  const record_counts=[];
  for(let ri=0;ri<records.length;ri++) {
    const [mask,encoded]=records[ri], label=V.map(i=>Math.floor(encoded / 8**i)%8%5);
    const support=V.filter(i=>((mask>>i)&1)===1);
    const activeEdges=new Set(edges.map(([i,j])=>13*i+j));
    for(const i of support)for(const j of support) {
      const adj=(label[i]+1)%5===label[j] || (label[j]+1)%5===label[i];
      require(activeEdges.has(13*i+j)===adj,'original support adjacency');
    }
    ticks.records++;
    const rows=[];
    for(let mode=0;mode<2;mode++) {
      const w=V.map(i=>support.includes(i)&&(mode===0||label[i]!==ri%5)?1+(i+ri)%2:0);
      const nonzero=V.find(i=>w[i]>0);
      if(sum(w)%2)w[nonzero]++;
      const project=x=>C.map(k=>sum(V.map(i=>label[i]===k?x[i]:0)));
      const W=project(w), M=sum(w)/2;
      require(new Set(W).size>1,'unequal class scenario');
      require(mode===0?W.every(c=>c>0):W.some(c=>c===0),'zero fibre fixture');
      ticks.capacity_scenarios++;ticks.unequal_class_scenarios++;
      if(mode)ticks.zero_class_scenarios++;
      const original=new Set(), quotient=new Set();
      let op=0,qp=0,np=0;
      visit(w,x=>{
        const y=project(x), a=q13(x), b=q5(y);
        require(a===b&&sum(y)===M&&y.every((v,i)=>v>=0&&v<=W[i]),'projection');
        original.add(a);op++;
      });
      const denominator=W.filter(c=>c>0).reduce((d,c)=>d*c/gcd(d,c),1);
      visit(W,y=>{
        const X=V.map(i=>W[label[i]]===0?0:y[label[i]]*w[i]*(denominator/W[label[i]]));
        require(X.every((x,i)=>Number.isSafeInteger(x)&&x>=0&&x<=denominator*w[i]),'box for rational lift');
        require(sum(X)===denominator*M&&project(X).every((v,i)=>v===denominator*y[i]),'mass and fibre inverse');
        const e=q5(y);
        const liftedEnergy=q13(X), expected=denominator*denominator*e;
        require(Number.isSafeInteger(liftedEnergy)&&Number.isSafeInteger(expected)&&liftedEnergy===expected,
          'original energy of rational lift');
        quotient.add(e);qp++;
        if(X.some(v=>v%denominator!==0))np++;
      });
      require(original.size===quotient.size&&[...original].every(e=>quotient.has(e)),'discrete energy sets');
      ticks.original_integer_halves+=op;ticks.quotient_integer_halves+=qp;
      ticks.exact_proportional_lifts+=qp;ticks.nonintegral_proportional_lifts+=np;
      ticks.distinct_energy_comparisons+=original.size;
      rows.push({class_capacities:W,half:M,original_halves:op,quotient_halves:qp,
        distinct_energies:original.size,nonintegral_lifts:np});
    }
    record_counts.push({mask,rows});
  }
  require(ticks.records===42&&ticks.zero_class_scenarios===42&&ticks.nonintegral_proportional_lifts>0,
    'coverage of all records and both denominator branches');
  return {counts:ticks,records:record_counts};
}

const root=new URL('./',import.meta.url);
const tables=readFileSync(new URL('CyclicFibreKernel.lean',root),'utf8');
const graph=readFileSync(new URL('../../FourBallSelectors.lean',root),'utf8');
const sha=s=>createHash('sha256').update(s).digest('hex');
if(sha(tables)!=='beabfe4edc67e15ac8acede985c9599280dece883443fb9c610fc25c9468d8e7'||sha(graph)!=='d606d652505a484bcea49a0a7ed68de7b734e94a10ce66a13d00827c0c5d36b3')throw Error('unbound originals');
const result=test(tables,graph);
result.kernel_sha256=sha(tables);
result.adjacency_sha256=sha(graph);
process.stdout.write(JSON.stringify(result,null,2)+'\n');
