export function selectPrefixes(item, depth) {
  const [at, rows, pivot, first, before, after, baseline] = item;
  const branches = [];

  function enumerate(vertex, used, remaining) {
    if (remaining === 0) {
      branches.push({vertex, used});
      return;
    }
    let choices = rows[vertex] & ~used;
    if (first !== null && vertex === pivot) choices &= first;
    while (choices) {
      const neighbor = 31-Math.clz32(choices);
      const bit = 1 << neighbor;
      choices ^= bit;
      enumerate(neighbor, used | bit, remaining-1);
    }
  }
  enumerate(pivot, 1 << pivot, depth);
  const width = branches.length;
  if (width > 26) return {at,depth,guard:first!==null,width,mask:-1,before:baseline,after:baseline,saved:0,storage:0};

  function search(vertex, used, remaining, initial) {
    let pending = initial;
    let cost = 0;
    function visit(v, occupied, length) {
      cost++;
      let choices = rows[v] & ~occupied;
      if (length === 1) {
        pending &= ~choices;
        return;
      }
      while (choices && pending) {
        const neighbor = 31-Math.clz32(choices);
        const bit = 1 << neighbor;
        choices ^= bit;
        visit(neighbor,occupied | bit,length-1);
      }
    }
    visit(vertex,used,remaining);
    return [pending,cost];
  }

  for (const branch of branches) {
    const [pending,cost] = search(branch.vertex,branch.used,15-depth,before);
    branch.hit = before ^ pending;
    branch.cost = cost;
  }

  // For each subset of targets reached, retain the least total cost and its branch mask.
  const covers = new Map([[0,[0,0]]]);
  for (const [index,branch] of branches.entries()) {
    for (const [old,[cost,mask]] of [...covers.entries()]) {
      const hit = old | branch.hit;
      const paid = cost+branch.cost;
      if (!covers.has(hit) || paid < covers.get(hit)[0]) covers.set(hit,[paid,mask | (1 << index)]);
    }
  }
  const required = before ^ after;
  if (!covers.has(required)) throw Error('Prefix family failed to cover a removed target');

  function replay(mask) {
    let cost = 0, index = 0, pending = before;
    function visit(vertex, used, remaining, level) {
      cost++;
      if (level === depth) {
        const branch = branches[index++];
        if (!branch || branch.vertex !== vertex || branch.used !== used) throw Error('Prefix order');
        if (!(mask & (1 << (index-1)))) {
          cost--;
          return;
        }
        const [next,extra] = search(vertex,used,remaining,pending);
        pending = next;
        cost += extra-1;
        return;
      }
      let choices = rows[vertex] & ~used;
      if (first !== null && vertex === pivot) choices &= first;
      while (choices && pending) {
        const neighbor = 31-Math.clz32(choices);
        const bit = 1 << neighbor;
        choices ^= bit;
        visit(neighbor,used | bit,remaining-1,level+1);
      }
    }
    visit(pivot,1 << pivot,15,0);
    if (pending !== after) throw Error('Changed retained targets');
    return cost;
  }

  const all = (1 << width)-1;
  if (replay(all) !== baseline) throw Error('Original search cost changed');
  const mask = covers.get(required)[1];
  const shortened = replay(mask);
  return {at,depth,guard:first!==null,width,mask:shortened<baseline?mask:all,
    before:baseline,after:Math.min(shortened,baseline),saved:Math.max(0,baseline-shortened),
    storage:1+Math.max(1,Math.ceil(width/7))};
}
