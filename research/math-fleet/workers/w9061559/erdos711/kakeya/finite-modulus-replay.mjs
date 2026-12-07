// Run with node finite-modulus-replay.mjs. No dependencies.
function anchoredSets(end, maxSize, visit) {
  if (maxSize < 1) return;
  const chosen = [0];
  function grow(start) {
    visit(chosen);
    if (chosen.length === maxSize) return;
    for (let v = start; v <= end; v++) {
      chosen.push(v);
      grow(v + 1);
      chosen.pop();
    }
  }
  grow(1);
}

function integerDirections(points, bound, length) {
  const occupied = new Set(points);
  const answer = [];
  for (let d = 1; d <= bound; d++) {
    for (const x of points) {
      let j = 1;
      while (j < length && occupied.has(x + j*d)) j++;
      if (j === length) {
        answer.push(d);
        break;
      }
    }
  }
  return answer;
}

// Intersect all t-step translates; a surviving start witnesses the row.
function cyclicDirections(points, bound, length, modulus) {
  const occupied = new Set(points);
  const answer = [];
  for (let d = 1; d <= bound; d++) {
    let starts = points;
    for (let t = 1; t < length && starts.length; t++) {
      starts = starts.filter(x => occupied.has((x + t*d) % modulus));
    }
    if (starts.length) answer.push(d);
  }
  return answer;
}

function cut(points, bound, modulus) {
  for (let j = 0; j < points.length; j++) {
    const right = j+1 < points.length ? points[j+1] : modulus + points[0];
    if (right - points[j] > bound) {
      return points.map(x => (x - (right % modulus) + modulus) % modulus);
    }
  }
  throw Error("missing gap");
}

function check() {
  let integerSets = 0, cyclicSets = 0, liftedDirectionChecks = 0;
  let comparisons = 0, failingComparisons = 0, nontrivialFailingComparisons = 0;
  const lengths = [1,2,3,4,5,7];
  for (let n = 1; n <= 6; n++) {
    for (let b = 1; b <= n; b++) {
      const cap = Math.floor((n-1)/b);
      const integerFails = lengths.map(() => false);
      anchoredSets(n*(cap-1),cap,points => {
        integerSets++;
        lengths.forEach((k,i) => {
          if (integerDirections(points,n,k).length > b*points.length) integerFails[i] = true;
        });
      });
      const first = Math.max(n,n*cap)+1;
      for (const modulus of [first,first+1,first+3]) {
        const cyclicFails = lengths.map(() => false);
        anchoredSets(modulus-1,cap,points => {
          cyclicSets++;
          const lifted = cut(points,n,modulus);
          lengths.forEach((k,i) => {
            const dirs = cyclicDirections(points,n,k,modulus);
            if (dirs.length > b*points.length) cyclicFails[i] = true;
            if (String(dirs) !== String(integerDirections(lifted,n,k))) {
              throw Error("lift changed a direction");
            }
            liftedDirectionChecks++;
          });
        });
        lengths.forEach((k,i) => {
          if (integerFails[i] !== cyclicFails[i]) throw Error("expansion mismatch");
          comparisons++;
          if (integerFails[i]) {
            failingComparisons++;
            if (k > 1) nontrivialFailingComparisons++;
          }
        });
      }
    }
  }
  let equalityBoundaryExamples = 0;
  for (let step = 1; step <= 6; step++) {
    for (let size = 2; size <= 7; size++) {
      const points = Array.from({length:size},(_,i) => i*step);
      if (!cyclicDirections(points,step,size+1,step*size).includes(step) ||
          integerDirections(points,step,size+1).includes(step)) throw Error("boundary");
      equalityBoundaryExamples++;
    }
  }
  return {integerSets,cyclicSets,liftedDirectionChecks,comparisons,
    failingComparisons,nontrivialFailingComparisons,equalityBoundaryExamples};
}
console.log(JSON.stringify(check(),null,2));
