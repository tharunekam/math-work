/** Enumerate unordered linear families on twelve sites up to site and line relabeling.
 * Refinement only separates distinguishable lines. The search visits every remaining
 * within-class line permutation, with a lower bound on each sorted incidence column.
 */
export function population(mask) {
  let count = 0;
  for (let bits = mask; bits !== 0; bits &= bits - 1) count++;
  return count;
}

function classNumbers(signatures) {
  const classes = Array.from(new Set(signatures)).sort();
  const labels = new Map(classes.map((signature, index) => [signature, index]));
  return signatures.map(signature => labels.get(signature));
}

function refineLabels(masks, labels, oppositeLabels) {
  return classNumbers(masks.map((mask, index) => {
    const incident = [];
    for (let bits = mask; bits !== 0; bits &= bits - 1) {
      const position = 31 - Math.clz32(bits & -bits);
      incident.push(oppositeLabels[position]);
    }
    incident.sort((a, b) => a - b);
    return labels[index] + ":" + incident.join(",");
  }));
}

function packedColumns(columns) {
  return String.fromCharCode(...Array.from(columns).sort((a,b) => a-b));
}

export function canonicalKey(rows) {
  if (rows.length === 0) return String.fromCharCode(...new Array(12).fill(0));
  const sites = Array.from({length: 12}, (_, site) =>
    rows.reduce((mask, row, index) => mask | (((row >>> site) & 1) << index), 0));
  let lineClass = classNumbers(rows.map(row => String(population(row))));
  let siteClass = classNumbers(sites.map(site => String(population(site))));
  let classCount = Math.max(...lineClass) + Math.max(...siteClass) + 2;
  for (;;) {
    const nextLines = refineLabels(rows, lineClass, siteClass);
    const nextSites = refineLabels(sites, siteClass, lineClass);
    lineClass = nextLines;
    siteClass = nextSites;
    const nextCount = Math.max(...lineClass) + Math.max(...siteClass) + 2;
    if (classCount === nextCount) break;
    classCount = nextCount;
  }

  const groups = [];
  for (let i = 0; i < rows.length; i++) (groups[lineClass[i]] ??= []).push(i);
  const available = groups.map(group => group.reduce((mask, row) => mask | (1 << row), 0));
  const start = [];
  let offset = 0;
  for (const group of groups) {
    start.push(offset);
    offset += group.length;
  }
  const fixed = new Uint16Array(12);
  let best;

  function lowerBound(group, position) {
    const columns = Array.from(fixed);
    for (let g = group; g < groups.length; g++) {
      const first = g === group ? position : start[g];
      for (let site = 0; site < 12; site++) {
        const incident = population(sites[site] & available[g]);
        columns[site] |= ((1 << incident) - 1) << first;
      }
    }
    return packedColumns(columns);
  }

  function search(group, position) {
    if (group === groups.length) {
      const candidate = packedColumns(fixed);
      if (best === undefined || candidate < best) best = candidate;
      return;
    }
    if (available[group] === 0) {
      search(group + 1, position);
      return;
    }
    if (best !== undefined && groups[group].length >= 4 && lowerBound(group, position) >= best) return;

    for (let candidates = available[group]; candidates !== 0; candidates &= candidates-1) {
      const choice = candidates & -candidates;
      const row = rows[31 - Math.clz32(choice)];
      available[group] ^= choice;
      for (let bits = row; bits !== 0; bits &= bits-1) {
        fixed[31 - Math.clz32(bits & -bits)] |= 1 << position;
      }
      search(group, position + 1);
      for (let bits = row; bits !== 0; bits &= bits-1) {
        fixed[31 - Math.clz32(bits & -bits)] ^= 1 << position;
      }
      available[group] ^= choice;
    }
  }
  search(0, 0);
  return best;
}

export function rowsFromKey(key, rank) {
  const rows = new Array(rank).fill(0);
  for (let site = 0; site < 12; site++) {
    const column = key.charCodeAt(site);
    for (let i = 0; i < rank; i++) rows[i] |= ((column >>> i) & 1) << site;
  }
  return rows;
}

export function extensionLayer(previous) {
  const next = new Set();
  let edges = 0;
  for (const rows of previous) {
    const sizes = rows.map(population);
    const minimum = Math.max(3, ...sizes);
    const loss = sizes.reduce((sum, n) => sum + n * (n - 1) / 2 - 1, 0);
    const siteClasses = new Map();
    for (let site = 0; site < 12; site++) {
      let mask = 0;
      for (let i = 0; i < rows.length; i++) mask |= ((rows[i] >>> site) & 1) << i;
      if (!siteClasses.has(mask)) siteClasses.set(mask, []);
      siteClasses.get(mask).push(site);
    }
    const fresh = siteClasses.get(0) ?? [];
    const occupied = Array.from(siteClasses).filter(([incidence]) => incidence !== 0);

    function extend(index, added, touched, size) {
      if (size > 5 || loss + size * (size - 1) / 2 - 1 > 23) return;
      if (index === occupied.length) {
        let mask = added;
        const limit = Math.min(fresh.length, 5 - size);
        for (let extra = 0; extra <= limit; extra++) {
          const n = size + extra;
          if (n >= minimum && loss + n * (n - 1) / 2 - 1 <= 23) {
            next.add(canonicalKey([...rows, mask]));
            edges++;
          }
          if (extra < fresh.length) mask |= 1 << fresh[extra];
        }
        return;
      }
      const [incidence, sites] = occupied[index];
      extend(index + 1, added, touched, size);
      if ((incidence & touched) === 0) {
        extend(index + 1, added | (1 << sites[0]), touched | incidence, size + 1);
      }
    }
    extend(0, 0, 0, 0);
  }
  return {keys: next, edges};
}
