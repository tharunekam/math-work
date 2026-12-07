/** Produce independently checkable Lean subtrees and a single upper-bound assembly. */
export function compilePositiveCases(regions) {
  const expected = [[55,59,25,5],[59,55,24,5],[55,59,24,17],[55,59,23,18],
    [59,55,23,18],[55,59,22,19],[59,55,22,19],[55,59,21,20],[59,55,21,20]];
  if (regions.length !== expected.length) throw Error('incomplete frontier');
  const namespace = 'Erdos142Interval90.Positive5559';
  const intro = '\nnamespace '+namespace+'\nopen Erdos142Interval90.ExteriorPartition\n' +
    'open Erdos142Interval90.PositiveExteriorCut\nopen FourTermInterval FourTermInterval.Extrema\n' +
    'set_option maxHeartbeats 0\nset_option maxRecDepth 131072\n\n';
  const finish='end '+namespace+'\n';
  const roots=[], tasks=[];
  let serial=0, leaves=0, splits=0;
  function decode(tree, l, r, yes, off, start) {
    const node={id:serial++,l,r,yes,off,start};
    if (typeof tree==='number') {
      if (!Number.isSafeInteger(tree) || tree<1 || tree>1600 || tree%2!==1) throw Error('leaf size');
      node.cost=tree; leaves++;
    } else {
      const [j,lo,hi]=tree;
      if (tree.length!==3 || !Number.isInteger(j) || j<start || j>=84 ||
          ((yes|off)&(1n<<BigInt(j)))) throw Error('invalid split');
      node.j=j; splits++;
      node.lo=decode(lo,l,r,yes,off|(1n<<BigInt(j)),j+1);
      node.hi=decode(hi,l,r,yes|(1n<<BigInt(j)),off,j+1);
      node.cost=1+node.lo.cost+node.hi.cost;
    }
    return node;
  }
  for (const [i,region] of regions.entries()) {
    const {a,b,l,r}=region;
    if (String([a,b,l,r])!==String(expected[i])) throw Error('wrong frontier');
    let yes=0n, off=0n;
    for (let j=0;j<6;j++) for (const [word,point] of [[a,j],[b,89-j]]) {
      if (word&(1<<j)) yes|=1n<<BigInt(point); else off|=1n<<BigInt(point);
    }
    if (yes!==BigInt(region.req) || off!==BigInt(region.off)) throw Error('endpoint mismatch');
    const before=leaves;
    const root=decode(region.tree,l,r,yes,off,6);
    if (root.cost!==region.nodes || leaves-before!==region.leaves) throw Error('size mismatch');
    roots.push(root);
  }
  function splitTasks(n) {
    if (n.cost<=6000) {tasks.push(n);return;}
    splitTasks(n.lo);splitTasks(n.hi);
  }
  roots.forEach(splitTasks);
  function term(n) {
    return n.lo ? '(.fork '+n.j+' '+term(n.lo)+' '+term(n.hi)+')' : '(.leaf '+n.start+')';
  }
  const name=n=>'case'+n.id;
  const goal=n=>'Excluded '+n.l+' '+n.r+' '+n.yes+' '+n.off;
  const proof=n=>'theorem '+name(n)+' : '+goal(n)+' :=\n  sound '+term(n)+' (by decide +kernel)\n';
  const barriers=new Set(tasks.map(t=>t.id));
  function assemble(n,declarations) {
    if (barriers.has(n.id)) return;
    assemble(n.lo,declarations);assemble(n.hi,declarations);
    declarations.push('private theorem '+name(n)+' : '+goal(n)+' :=\n  split_site (j := '+n.j+
      ') (by decide) '+name(n.lo)+' '+name(n.hi)+'\n');
  }
  const weight=tasks.reduce((n,t)=>n+t.cost,0);
  const bins=Array.from({length:Math.ceil(weight/32000)},(_,id)=>({id,cost:0,items:[]}));
  const lanes=Array.from({length:32},(_,lane)=>({lane,cost:0,modules:[]}));
  const least=xs=>xs.reduce((a,b)=>a.cost<=b.cost?a:b);
  for (const t of [...tasks].sort((a,b)=>b.cost-a.cost||a.id-b.id)) {
    const bin=least(bins);bin.items.push(t);bin.cost+=t.cost;
  }
  const modules={};
  for (const bin of [...bins].sort((a,b)=>b.cost-a.cost||a.id-b.id)) {
    const label='Positive5559Page'+String(bin.id).padStart(3,'0');
    modules[label]={source:'import PositiveExteriorCut\n'+intro+bin.items.map(proof).join('\n')+'\n'+finish,
      exports:bin.items.map(n=>namespace+'.'+name(n))};
    const lane=least(lanes);lane.modules.push(label);lane.cost+=bin.cost;
  }
  const declarations=[];
  roots.forEach(n=>assemble(n,declarations));
  declarations.push('theorem upper {s : Nat → Bool} (free : Free s 90)\n'+
    '    (present : Erdos142Interval90.SparseMidpoint.Known s 90 Erdos142Interval90.SharpExterior5559.required)\n'+
    '    (missing : ∀ i < 90, Erdos142Interval90.SharpExterior5559.absent.testBit i = true → s i = false) :\n'+
    '    count s 0 90 ≤ 40 :=\n  Erdos142Interval90.SharpExterior5559.upper_of_cases '+roots.map(name).join(' ')+' free present missing\n');
  const complete=Object.keys(modules).sort().map(n=>'import '+n+'\n').join('')+'import SharpExterior5559\n'+
    intro+declarations.join('\n')+'\n'+finish;
  const calibration=tasks.filter(n=>n.lo).sort((a,b)=>a.cost-b.cost||a.id-b.id)[0];
  return {modules,lanes,complete,sample:'import PositiveExteriorCut\n'+intro+proof(calibration)+finish,
    sample_export:namespace+'.'+name(calibration),statistics:{regions:regions.length,leaves,splits,
      kernel_subtrees:tasks.length,modules:bins.length,states:roots.reduce((a,b)=>a+b.cost,0)}};
}
