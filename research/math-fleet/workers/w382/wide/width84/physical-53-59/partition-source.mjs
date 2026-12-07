/** Convert a complete physical binary partition into small, independently elaborated Lean modules. */
export function makeSources(cuts, rows) {
  if (cuts.length !== 512 || rows.length !== 512) throw Error("incomplete prefix domain");
  const endpoints = [53, 59];
  let required = 0n, absent = 0n;
  for (let i = 0; i < 6; i++) {
    for (const [mask,site] of [[endpoints[0],i],[endpoints[1],89-i]]) {
      const point = 1n << BigInt(site);
      if (mask & (1 << i)) required |= point; else absent |= point;
    }
  }
  const nodes = [];
  function make(yes, no, start, prefix) {
    const node = {id:nodes.length, yes, no, start};
    nodes.push(node);
    let code = prefix;
    if (start === 15 && typeof prefix === "number") {
      const row = rows[prefix];
      if (row.prefix !== prefix || BigInt(row.required) !== yes || BigInt(row.absent) !== no ||
          cuts[prefix][0] !== prefix) throw Error("physical prefix differs from original search");
      code = {tree:cuts[prefix][1], expected:row.nodes};
    }
    const tree = typeof code === "object" ? code.tree : undefined;
    if (typeof tree === "number") {
      if (!Number.isInteger(tree) || tree < 1 || tree > 1535 || tree % 2 !== 1) throw Error("leaf cost");
      node.cost = tree;
    } else {
      const site = tree === undefined ? start : tree[0];
      if (!Number.isInteger(site) || site < start || site >= 84) throw Error("invalid split position");
      node.site = site;
      const bit = 1n << BigInt(site);
      if ((yes | no) & bit) throw Error("repeated decision");
      const left = tree === undefined ? prefix : {tree:tree[1]};
      const right = tree === undefined ? prefix + 2**(start-6) : {tree:tree[2]};
      node.lo = make(yes, no | bit, site+1, left);
      node.hi = make(yes | bit, no, site+1, right);
      node.cost = 1 + node.lo.cost + node.hi.cost;
    }
    if (typeof code === "object" && code.expected !== undefined && node.cost !== code.expected)
      throw Error("a prefix tree disagrees with its independent exhaustive row");
    return node;
  }
  const root = make(required, absent, 6, 0);
  const frontier = [], front = new Set();
  function cut(n) {
    if (n.cost <= 8191) {frontier.push(n);front.add(n.id);return;}
    cut(n.lo);cut(n.hi);
  }
  cut(root);
  const nGroups = Math.ceil(frontier.reduce((t,n)=>t+n.cost,0) / 16000);
  const groups = Array.from({length:nGroups},(_,i)=>({index:i,cost:0,roots:[]}));
  function lightest(bins) {return bins.reduce((a,b)=>a.cost<=b.cost?a:b);}
  for (const n of [...frontier].sort((a,b)=>b.cost-a.cost||a.id-b.id)) {
    const bin=lightest(groups);bin.cost+=n.cost;bin.roots.push(n);
  }
  const lanes=Array.from({length:16},()=>({cost:0,modules:[]}));
  const records = {};
  const imports="import ExteriorPartition\n";
  const header="\nnamespace Erdos142Interval90.Exterior5359\nopen Erdos142Interval90.ExteriorPartition\nset_option maxHeartbeats 0\nset_option maxRecDepth 131072\n\n";
  const end="end Erdos142Interval90.Exterior5359\n";
  const full="Erdos142Interval90.Exterior5359.";
  const claim=n=>"Excluded 21 21 "+n.yes+" "+n.no;
  const tag=n=>"part"+n.id;
  function emit(n, publicRoot, body, stop) {
    if (stop?.has(n.id)) return;
    if (n.lo) {emit(n.lo,false,body,stop);emit(n.hi,false,body,stop);}
    const rhs=n.lo ? "split_site (j := "+n.site+") (by decide) "+tag(n.lo)+" "+tag(n.hi)
      : "close (start := "+n.start+") (by decide) (by decide +kernel)";
    body.push((publicRoot?"":"private ")+"theorem "+tag(n)+" : "+claim(n)+" :=\n  "+rhs+"\n");
  }
  for (const g of [...groups].sort((a,b)=>b.cost-a.cost||a.index-b.index)) {
    const name="Exterior5359Part"+String(g.index).padStart(3,"0");
    const body=[];
    for(const n of g.roots)emit(n,true,body);
    const lane=lightest(lanes);lane.cost+=g.cost;lane.modules.push(name);
    records[name]={source:imports+header+body.join("\n")+"\n"+end,exports:g.roots.map(n=>full+tag(n))};
  }
  const partNames=Object.keys(records).sort(),body=[];
  emit(root,false,body,front);
  body.push("/-- Opposite six-site endpoint words 53 and 59 forbid a balanced 42-point board. -/\ntheorem entire_exterior : "
    +claim(root)+" := "+tag(root)+"\n");
  const joined=partNames.map(n=>"import "+n+"\n").join("")+header+body.join("\n")+"\n"+end;
  const calibration=nodes.filter(n=>n.lo&&!n.lo.lo&&!n.hi.lo&&n.cost>1600)
    .sort((a,b)=>a.cost-b.cost||a.id-b.id)[0];
  if (!calibration) throw Error("missing genuinely branching calibration");
  const pilot=[];emit(calibration,true,pilot);
  const sample={source:imports+header+pilot.join("\n")+"\n"+end,exports:[full+tag(calibration)]};
  return {records,lanes,joined,sample,summary:{prefixes:rows.length,physical_splits:nodes.filter(n=>n.lo).length,
    leaf_certificates:nodes.filter(n=>!n.lo).length,whole_nodes:root.cost,fragments:frontier.length,
    modules:groups.length,largest_leaf:Math.max(...nodes.filter(n=>!n.lo).map(n=>n.cost)),
    calibration_nodes:calibration.cost,endpoints,required:String(required),absent:String(absent)}};
}
