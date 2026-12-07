/** Emit disjoint, ordinary-kernel proof modules for the eight physical population exclusions. */
export function compileCases(regions) {
  const expected = [[53,59,24,5],[59,53,24,4],[53,59,23,18],[59,53,23,18],
    [53,59,22,19],[59,53,22,19],[53,59,21,20],[59,53,21,20]];
  const leanNamespace = 'Erdos142Interval90.Sharp5359Parts';
  const intro = '\nnamespace '+leanNamespace+'\nopen Erdos142Interval90.ExteriorPartition\n'
    +'open FourTermInterval FourTermInterval.Extrema\nset_option maxHeartbeats 0\nset_option maxRecDepth 131072\n\n';
  const end = 'end '+leanNamespace+'\n';
  const nodes=[], roots=[];
  if(regions.length!==expected.length) throw Error('incomplete population frontier');
  for(const [i,region] of regions.entries()) {
    const {a,b,l,r,req,off,tree}=region;
    if(String([a,b,l,r])!==String(expected[i])) throw Error('incorrect population frontier');
    let positives=0n, negatives=0n;
    for(let j=0;j<6;j++) for(const [m,k] of [[a,j],[b,89-j]]) {
      const bit=1n<<BigInt(k);
      if(m&(1<<j))positives|=bit;else negatives|=bit;
    }
    if(String(positives)!==req||String(negatives)!==off)throw Error('physical endpoint mismatch');
    const previous=nodes.length;
    function decode(t,yes,no,start) {
      const node={id:nodes.length,l,r,yes,no,start};
      nodes.push(node);
      if(Array.isArray(t)) {
        const [site,lo,hi]=t;
        if(t.length!==3||!Number.isInteger(site)||site<start||site>=84)throw Error('split coordinate');
        const bit=1n<<BigInt(site);
        if((yes|no)&bit)throw Error('repeated split');
        node.site=site;
        node.lo=decode(lo,yes,no|bit,site+1);
        node.hi=decode(hi,yes|bit,no,site+1);
        node.cost=1+node.lo.cost+node.hi.cost;
      } else {
        if(!Number.isInteger(t)||t<1||t>1535||t%2!==1)throw Error('invalid terminal size');
        node.cost=t;
      }
      return node;
    }
    const root=decode(tree,positives,negatives,6);
    if(root.cost!==region.nodes||nodes.length-previous!==2*region.leaves-1)throw Error('region statistics');
    roots.push(root);
  }
  const mark=n=>'n'+n.id;
  const goal=n=>'Excluded '+n.l+' '+n.r+' '+n.yes+' '+n.no;
  const declaration=(n,pub)=> (pub?'':'private ')+'theorem '+mark(n)+' : '+goal(n)+' :=\n  '+
    (n.lo?'split_site (j := '+n.site+') (by decide) '+mark(n.lo)+' '+mark(n.hi)
         :'close (start := '+n.start+') (by decide) (by decide +kernel)')+'\n';
  const frontier=[];
  function divide(n) {
    if(n.cost<=8191) frontier.push(n);
    else {divide(n.lo);divide(n.hi);}
  }
  roots.forEach(divide);
  function lighter(a,b) {return a.cost<=b.cost?a:b;}
  const number=Math.ceil(frontier.reduce((s,n)=>s+n.cost,0)/18000);
  const groups=Array.from({length:number},(_,index)=>({index,cost:0,roots:[]}));
  const lanes=Array.from({length:32},()=>({cost:0,modules:[]}));
  for(const branch of [...frontier].sort((a,b)=>b.cost-a.cost||a.id-b.id)) {
    const bin=groups.reduce(lighter);
    bin.roots.push(branch);bin.cost+=branch.cost;
  }
  const barriers=new Set(frontier.map(x=>x.id));
  function emit(n, pub, lines, cut) {
    if(cut&&barriers.has(n.id))return;
    if(n.lo){emit(n.lo,false,lines,cut);emit(n.hi,false,lines,cut);}
    lines.push(declaration(n,pub));
  }
  const modules={};
  for(const group of [...groups].sort((a,b)=>b.cost-a.cost||a.index-b.index)) {
    const name='Sharp5359Piece'+String(group.index).padStart(3,'0');
    const body=[];
    for(const node of group.roots)emit(node,true,body,false);
    const lane=lanes.reduce(lighter);lane.cost+=group.cost;lane.modules.push(name);
    modules[name]={source:'import ExteriorPartition\n'+intro+body.join('\n')+'\n'+end,
      exports:group.roots.map(n=>leanNamespace+'.'+mark(n))};
  }
  const body=[];
  for(const n of roots)emit(n,false,body,true);
  const seq=roots.map(mark).join(' ');
  body.push('/-- The exact fixed exterior permits at most forty sites, for every distribution in the two halves. -/\n'
    +'theorem upper {s : Nat → Bool} (free : Free s 90)\n'
    +'    (known : Erdos142Interval90.SparseMidpoint.Known s 90 Erdos142Interval90.SharpExterior5359.required)\n'
    +'    (missing : ∀ i < 90, Erdos142Interval90.SharpExterior5359.absent.testBit i = true → s i = false) :\n'
    +'    count s 0 90 ≤ 40 :=\n  Erdos142Interval90.SharpExterior5359.upper_of_cases '
    +seq+' free known missing\n');
  body.push(`/-- Reflection proves the same sharp upper bound after interchanging the two exterior words. -/\ntheorem upper_swapped : Erdos142Interval90.ReflectedExterior.Bounded 40\n    Erdos142Interval90.SharpExterior5359.otherRequired Erdos142Interval90.SharpExterior5359.otherAbsent := by\n  apply Erdos142Interval90.ReflectedExterior.transport_upper\n  have pos : Erdos142Interval90.ReflectedExterior.reverseMask Erdos142Interval90.SharpExterior5359.otherRequired = Erdos142Interval90.SharpExterior5359.required := by decide +kernel\n  have neg : Erdos142Interval90.ReflectedExterior.reverseMask Erdos142Interval90.SharpExterior5359.otherAbsent = Erdos142Interval90.SharpExterior5359.absent := by decide +kernel\n  rw [pos,neg]\n  intro board free known missing\n  exact upper free known missing\n`);
  const imports=Object.keys(modules).sort().map(n=>'import '+n+'\n').join('')+'import SharpExterior5359\n';
  const joined=imports+intro+body.join('\n')+'\n'+end;
  const pilot=nodes.filter(n=>n.lo&&!n.lo.lo&&!n.hi.lo && n.cost>=1600)
    .sort((a,b)=>a.cost-b.cost||a.id-b.id)[0];
  const sample=[];emit(pilot,true,sample,false);
  return {modules,lanes,joined,pilot:{source:'import ExteriorPartition\n'+intro+sample.join('\n')+'\n'+end,
    exports:[leanNamespace+'.'+mark(pilot)]},statistics:{regions:regions.length,leaves:nodes.filter(n=>!n.lo).length,
    cuts:nodes.filter(n=>n.lo).length,source_modules:groups.length,subtrees:frontier.length,
    visits:roots.reduce((s,n)=>s+n.cost,0),largest_leaf:Math.max(...nodes.filter(n=>!n.lo).map(n=>n.cost))}};
}
