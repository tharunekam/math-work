function independentCapacity(lastOrder) {
  const singles = new Uint32Array(lastOrder + 1);
  const choices = Array(lastOrder + 1).fill(null);
  let descriptors = 0;
  for (const side of [5,7,9,11]) {
    const layers = (side + 1) / 2;
    for (let labelCount = 1; labelCount <= side * side; labelCount++) {
      for (let full = 0; full <= layers; full++) {
        const maxPartial = full === layers ? 0 : side * 2 - 1;
        for (let partial = 0; partial <= maxPartial; partial++) {
          const minimumOrder = 2 * labelCount + 2 * side * full + partial;
          if (minimumOrder > lastOrder) continue;
          const partialLeft = Math.floor(partial / 2), partialRight = partial - partialLeft;
          const cells = full * labelCount + Math.min(labelCount, partialLeft * partialRight);
          descriptors++;
          if (cells > singles[minimumOrder]) {
            singles[minimumOrder] = cells;
            choices[minimumOrder] = {type:"grid",side,labelCount,full,partial,minimumOrder,cells};
          }
        }
      }
    }
  }
  for (let left = 1; 2 * left * left + 2 * left <= lastOrder; left++) {
    for (let right = left; ; right++) {
      const cells = left * right, minimumOrder = 2 * cells + left + right;
      if (minimumOrder > lastOrder) break;
      descriptors++;
      if (cells > singles[minimumOrder]) {
        singles[minimumOrder] = cells;
        choices[minimumOrder] = {type:"rational",left,right,cells,minimumOrder};
      }
    }
  }
  for (let order = 1; order <= lastOrder; order++) {
    if (singles[order] < singles[order-1]) {
      singles[order] = singles[order-1];
      choices[order] = choices[order-1];
    }
  }
  const capacities = singles.slice(), parts = Array.from(capacities,(v,i)=>[i]);
  let pairTests = 0;
  for (let left = 0; left <= lastOrder; left++) {
    for (let right = 0; right <= lastOrder-left; right++) {
      const cells = singles[left] + singles[right], order = left+right;
      pairTests++;
      if (cells > capacities[order]) {
        capacities[order] = cells;
        parts[order] = [left,right];
      }
    }
  }
  const triangle = n => n * (n - 1) / 2;
  const base = (lastOrder + 1) / 2, cutoff = triangle(base-2);
  const attainable = new Uint8Array(cutoff+1);
  for (let order=0;order<=lastOrder;order++) {
    const top=triangle(order);
    for(let cells=0;cells<=capacities[order];cells++) {
      const total=top-2*cells;
      if(total>=0&&total<=cutoff)attainable[total]=1;
    }
  }
  const missing=[];
  for(let total=347;total<=cutoff;total++){if(!attainable[total])missing.push(total);}
  let minExcess=Infinity;
  for(let order=base;order<=lastOrder;order++)minExcess=Math.min(minExcess,2*capacities[order]-3*order);
  return {base,lastOrder,cutoff,singles:[...singles],capacities:[...capacities],parts,choices,descriptors,pairTests,minExcess,missing};
}

function checkGridCertificate(grids) {
  if (grids.length !== 5) throw Error("Five grids required");
  for (const grid of grids) {
    if (grid.length !== 81 || new Set(grid).size !== 81 ||
        grid.some(position => !Number.isInteger(position) || position < 0 || position >= 81)) {
      throw Error("Grid is not a permutation");
    }
  }
  let pairs = 0;
  for (let first = 0; first < 81; first++) {
    for (let second = first + 1; second < 81; second++) {
      let collisions = 0;
      for (const grid of grids) {
        const a = grid[first], b = grid[second];
        collisions += Number(Math.floor(a / 9) === Math.floor(b / 9) || a % 9 === b % 9);
      }
      if (collisions !== 1) throw Error("Pair collision count " + first + "," + second);
      pairs++;
    }
  }
  return {positions:405, unorderedPairs:pairs, collisionsPerPair:1};
}

function verifyF9Descriptors(grids) {
  let descriptors = 0, retainedCells = 0;
  for (let labels = 1; labels <= 81; labels++) {
    for (let full = 0; full <= grids.length; full++) {
      const maximumPartial = full === grids.length ? 0 : 17;
      for (let partial = 0; partial <= maximumPartial; partial++) {
        const left = Math.floor(partial / 2), right = partial - left;
        const rectangle = [], outside = [];
        for (let label = 0; label < 81; label++) {
          const point = full < grids.length ? grids[full][label] : -1;
          if (partial > 0 && Math.floor(point / 9) < left && point % 9 < right) {
            rectangle.push(label);
          } else outside.push(label);
        }
        const selected = rectangle.concat(outside).slice(0, labels);
        if (selected.length !== labels || new Set(selected).size !== labels) throw Error("Selected labels");
        let actual = 0;
        for (let layer = 0; layer < full; layer++) {
          const cells = new Set(selected.map(label => grids[layer][label]));
          if (cells.size !== labels) throw Error("Full grid capacity");
          actual += cells.size;
        }
        if (partial > 0) {
          for (const label of selected) {
            const point = grids[full][label];
            if (Math.floor(point / 9) < left && point % 9 < right) actual++;
          }
        }
        const claimed = labels * full + Math.min(labels, left * right);
        if (actual !== claimed) throw Error("Descriptor cell count");
        descriptors++;
        retainedCells += actual;
      }
    }
  }
  return {descriptors, retainedCells};
}

const grids = [[0,9,18,27,36,45,54,63,72,19,1,10,46,28,37,73,55,64,11,20,2,38,47,29,65,74,56,57,66,75,3,12,21,30,39,48,76,58,67,22,4,13,49,31,40,68,77,59,14,23,5,41,50,32,33,42,51,60,69,78,6,15,24,52,34,43,79,61,70,25,7,16,44,53,35,71,80,62,17,26,8],[0,77,43,71,28,21,49,15,56,68,34,18,46,12,62,6,74,40,52,9,59,3,80,37,65,31,24,44,1,75,22,69,29,54,50,16,19,66,35,60,47,13,41,7,72,57,53,10,38,4,78,25,63,32,76,42,2,27,23,70,17,55,48,33,20,67,14,61,45,73,39,8,11,58,51,79,36,5,30,26,64],[0,66,51,38,23,62,73,31,16,76,34,10,3,69,45,41,26,56,44,20,59,79,28,13,6,63,48,68,53,2,22,61,37,30,15,72,33,9,75,71,47,5,25,55,40,19,58,43,27,12,78,65,50,8,52,1,67,60,36,21,17,74,32,11,77,35,46,4,70,54,39,24,57,42,18,14,80,29,49,7,64],[0,20,10,60,80,70,30,50,40,76,66,59,46,36,29,25,15,8,44,34,51,14,4,21,65,55,72,68,58,75,38,28,45,17,7,24,33,53,43,3,23,13,54,74,64,19,9,2,79,69,62,49,39,32,52,42,35,22,12,5,73,63,56,11,1,18,71,61,78,41,31,48,57,77,67,27,47,37,6,26,16],[0,13,26,32,42,46,61,65,75,1,14,24,30,43,47,62,63,76,2,12,25,31,44,45,60,64,77,3,16,20,35,36,49,55,68,78,4,17,18,33,37,50,56,66,79,5,15,19,34,38,48,54,67,80,6,10,23,29,39,52,58,71,72,7,11,21,27,40,53,59,69,73,8,9,22,28,41,51,57,70,74]];
const gridAudit = checkGridCertificate(grids);
const descriptorAudit = verifyF9Descriptors(grids);
const model = independentCapacity(445);
if (model.base !== 223 || model.cutoff !== 24310 || model.capacities[222] !== 332 ||
    model.capacities[223] !== 335 || model.minExcess !== 0 || model.missing.length !== 3369 ||
    model.missing.at(-1) !== 22159) throw Error("Capacity or finite-band mismatch");
console.log(JSON.stringify({gridAudit, descriptorAudit, model}, null, 2));
export {independentCapacity, checkGridCertificate, verifyF9Descriptors};
