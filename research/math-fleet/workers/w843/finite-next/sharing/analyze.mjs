import {readFileSync, writeFileSync} from "node:fs";
import {join} from "node:path";

function analyze(cutoff, length, head, labels, readProfile) {
  const nodes = new Map();
  const roots = [];
  const interval = Array.from({length}, (_, index) => index + 1);
  const key = fixed => fixed.map(([prime, residue]) => prime+"."+residue).join(",");

  function collect(tree, fixed, sites) {
    const id = key(fixed);
    if (nodes.has(id) || !sites.length) throw Error("invalid or repeated phase");
    const node = {id, fixed, size:sites.length, min:sites[0], max:sites.at(-1), children:[], leaves:1};
    nodes.set(id, node);
    if (tree.prime) {
      const p = tree.prime;
      node.children = tree.children.map((child, residue) =>
        collect(child, [...fixed, [p, residue]], sites.filter(site => site % p !== residue)));
      node.leaves = node.children.reduce((n, child) => n + nodes.get(child).leaves, 0);
    }
    return id;
  }
  for (const label of labels) {
    const row = readProfile(label);
    const fixed = [[2, 0], [3, Number(label[0])], [5, Number(label[1])]];
    roots.push(collect(row.tree, fixed, interval.filter(n => fixed.every(([p,r]) => n%p !== r))));
  }

  // Strict rank within each depth prevents cycles. Ordinary child edges increase depth.
  function rank(a, b) {
    return a.leaves - b.leaves || a.size - b.size || (a.id < b.id ? -1 : Number(a.id > b.id));
  }
  let proposals = 0;
  for (const source of nodes.values()) {
    for (const sign of [1,-1]) {
      const first = sign === 1 ? 1-source.min : 1+source.max;
      const last = sign === 1 ? length-source.max : length+source.min;
      for (let shift=first; shift<=last; shift++) {
        const phase = source.fixed.map(([p,r]) => [p, ((sign*r+shift)%p+p)%p]);
        const target = nodes.get(key(phase));
        if (!target || rank(source, target) >= 0) continue;
        if (source.size > target.size) throw Error("invalid domain inclusion");
        if (!target.alias || rank(source,nodes.get(target.alias.source)) < 0) {
          target.alias = {source:source.id, sign, shift};
          proposals++;
        }
      }
    }
  }

  const seen = new Set();
  const links = [];
  let leaves = 0;
  let joins = 0;
  function visit(id) {
    if (seen.has(id)) return;
    const node = nodes.get(id);
    if (node.alias) {
      visit(node.alias.source);
      links.push({target:id, ...node.alias});
    } else if (node.children.length) {
      node.children.forEach(visit);
      joins++;
    } else {
      leaves++;
    }
    seen.add(id);
  }
  roots.forEach(visit);
  return {
    cutoff, length, head, roots:labels, total_nodes:nodes.size,
    unshared_leaves:roots.reduce((n,id) => n+nodes.get(id).leaves,0),
    weighted_leaves:leaves, ordinary_joins:joins, aliases:links.length,
    emitted:seen.size, proposals, links,
  };
}

function replay(share, primes) {
  const phase = id => id.split(",").map(item => item.split(".").map(Number));
  const mod = (n,p) => (n%p+p)%p;
  let identities = 0;
  let sites = 0;
  let agreements = 0;
  for (const item of share.links) {
    const source = phase(item.source);
    const target = phase(item.target);
    const {sign, shift} = item;
    if (sign !== 1 && sign !== -1) throw Error("bad orientation");
    const move = n => Math.max(0, sign*n+shift);
    function back(p,r) {
      if (sign === -1) return shift+p-r;
      return shift >= 0 ? r+p-mod(shift,p) : r-shift;
    }
    for (const [p,r] of source) {
      if (!target.some(([q,s]) => q === p && mod(back(p,s),p) === r)) {
        throw Error("fixed residue is not preserved");
      }
      agreements++;
    }
    for (let n=1; n<=share.length; n++) {
      if (source.some(([p,r]) => primes.includes(p) && n%p === r)) continue;
      const image = move(n);
      if (image < 1 || image > share.length) throw Error("site moved outside interval");
      sites++;
      for (const p of primes) {
        if (n%p !== mod(back(p,image%p),p)) throw Error("bad residue pullback");
        identities++;
      }
    }
  }
  return {aliases:share.links.length, fixed_profile_identities:agreements,
          mapped_sites:sites, prime_residue_identities:identities};
}

const [directory, head, output] = process.argv.slice(2);
const manifest = JSON.parse(readFileSync(join(directory,"compact/aligned-manifest.json")));
const witness = JSON.parse(readFileSync(join(directory,"witness"+manifest.cutoff+".json")));
const labels = manifest.representatives.map(row => row.label);
const read = label => JSON.parse(readFileSync(join(directory,"compact/profiles",label+".json")));
const report = analyze(manifest.cutoff, manifest.length, head, labels, read);
report.replay = replay(report, witness.primes);
writeFileSync(output, JSON.stringify(report,null,2)+"\n");
