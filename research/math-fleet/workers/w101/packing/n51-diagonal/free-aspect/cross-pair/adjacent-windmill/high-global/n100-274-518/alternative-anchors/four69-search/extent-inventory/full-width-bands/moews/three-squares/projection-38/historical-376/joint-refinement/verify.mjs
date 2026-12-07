export function verify(certificate, recipeRows) {
  const limit = certificate.domain;
  const costs = certificate.cost;
  const must = certificate.mandatory.map(hex => BigInt('0x' + hex));
  const parents = Array.from({length: certificate.largestParent + 1}, () => []);
  const bit = label => 1n << BigInt(label - 1);
  const mask = labels => labels.reduce((total, label) => total | bit(label), 0n);
  const area = labels => labels.reduce((total, label) => total + label * (label + 1), 0);
  const demand = (condition, message) => { if (!condition) throw Error(message); };

  demand(limit === 100 && costs.length === parents.length && must.length === parents.length, 'domain');
  for (let parent = 1; parent < parents.length; parent++) {
    demand(must[parent] >= 0n && must[parent] < (1n << BigInt(limit)), 'mandatory label range');
    demand(Number.isInteger(costs[parent]) && costs[parent] >= 0 && costs[parent] <= 101, 'price range');
    if (parent <= limit) {
      demand(costs[parent] <= 1 && (must[parent] & ~bit(parent)) === 0n, 'literal stopping bound');
      parents[parent].push({id: 'stop', labels: null});
    }
  }
  for (const [parent, children] of recipeRows) {
    if (parent >= parents.length) continue;
    demand(children.every(k => k > 0 && k < parent), 'strict decrease');
    demand(new Set(children).size === children.length && area(children) === parent * (parent + 1), 'recipe area');
    const sum = children.reduce((total, k) => total + costs[k], 0);
    let forced = 0n;
    let collision = false;
    for (const k of children) {
      if (forced & must[k]) collision = true;
      forced |= must[k];
    }
    // A disjoint realization within the label budget induces distinct forced labels in its children.
    if (!collision && sum <= limit) {
      demand(costs[parent] <= sum && (must[parent] & ~forced) === 0n, 'inductive bound');
    }
    parents[parent].push({id: mask(children).toString(16), labels: children});
  }

  function impossible(slots, used) {
    let forced = mask(used);
    let sum = used.length;
    if (new Set(used).size !== used.length) return true;
    for (const k of slots) {
      if (forced & must[k]) return true;
      forced |= must[k];
      sum += costs[k];
    }
    return sum > limit;
  }

  let verified = 0;
  let branchNodes = 0;
  let rawAlternatives = 0;
  function checkTree(slots, used, proof) {
    if (impossible(slots, used)) {
      demand(proof === null, 'unexpected branch below a contradiction');
      return;
    }
    demand(Array.isArray(proof) && proof.length === 2 && slots.includes(proof[0]), 'missing decision');
    const [k, children] = proof;
    const rest = slots.slice();
    rest.splice(rest.indexOf(k), 1);
    const visited = new Set();
    branchNodes++;
    for (const choice of parents[k]) {
      rawAlternatives++;
      const next = choice.labels ? rest.concat(choice.labels) : rest;
      const taken = choice.labels ? used : used.concat(k);
      if (impossible(next, taken)) {
        if (Object.hasOwn(children, choice.id)) {
          demand(children[choice.id] === null, 'incorrect immediate leaf');
          visited.add(choice.id);
        }
      } else {
        demand(Object.hasOwn(children, choice.id), 'missing feasible alternative');
        visited.add(choice.id);
        checkTree(next, taken, children[choice.id]);
      }
    }
    demand(visited.size === Object.keys(children).length, 'invalid extra branch');
  }

  const pairs = new Set();
  for (const [first, second, tree] of certificate.proofs) {
    const a = certificate.first[first];
    const b = certificate.second[second];
    for (const [board, side] of [[a, 350], [b, 376]]) {
      demand(area(board.labels) === side * side && mask(board.labels).toString(16) === board.mask, 'root geometry inventory');
    }
    checkTree(a.labels.concat(b.labels), [], tree);
    const id = first + '/' + second;
    demand(!pairs.has(id), 'duplicate root pair');
    pairs.add(id);
    verified++;
  }
  demand(pairs.size === certificate.first.length * certificate.second.length, 'incomplete Cartesian product');
  return {verified, branchNodes, rawAlternatives, recipeCount: recipeRows.length};
}
