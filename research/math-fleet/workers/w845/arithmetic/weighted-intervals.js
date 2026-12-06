"use strict";

// Encode lo <= sum_i(weight_i * [literal_i]) <= hi.
// Literals are signed, one-based DIMACS numbers. In particular -l is the
// Boolean complement of l. The caller allocates all original variables first.
// API callbacks are newVariable() -> positive DIMACS literal and
// addClause(array of signed DIMACS literals).
function makeWeightedIntervals(newVariable, addClause) {
  const truth = newVariable();
  addClause([truth]);
  let gates = 0, clauses = 1;

  function emit(literals) {
    if (literals.includes(truth)) return;
    addClause(literals.filter(x => x !== -truth));
    ++clauses;
  }

  function choose(test, high, low) {
    if (high === low) return high;
    if (high === truth && low === -truth) return test;
    if (high === -truth && low === truth) return -test;
    const node = newVariable();
    // node iff (test ? high : low)
    emit([-node, -test, high]);
    emit([-node, test, low]);
    emit([node, -test, -high]);
    emit([node, test, -low]);
    ++gates;
    return node;
  }

  function requireInterval(input, lower, upper, order = "weight") {
    if (!Number.isSafeInteger(lower) || !Number.isSafeInteger(upper))
      throw Error("integral interval required");
    if (lower > upper) { emit([]); return; }
    const terms = [];
    for (const [index, term] of input.entries()) {
      const {literal, weight} = term;
      if (!Number.isSafeInteger(literal) || literal === 0 ||
          !Number.isSafeInteger(weight)) throw Error("invalid weighted literal");
      if (weight === 0) continue;
      if (weight < 0) {
        // (-w) [l] equals w [not l] - w.
        lower -= weight;
        upper -= weight;
      }
      terms.push({weight:Math.abs(weight), literal:weight < 0 ? -literal : literal, index});
    }
    if (order === "weight") {
      terms.sort((a,b) => b.weight - a.weight || b.index - a.index);
    } else if (order === "reverse") {
      terms.reverse();
    } else if (order !== "input") {
      throw Error("unknown decision order");
    }
    const tail = Array(terms.length + 1).fill(0);
    for (let i = terms.length - 1; i >= 0; --i) tail[i] = tail[i + 1] + terms[i].weight;
    if (![lower, upper, upper - lower, tail[0]].every(Number.isSafeInteger))
      throw Error("increase integer precision");

    const width = upper - lower;
    const cache = terms.map(() => new Map());
    function build(i, remainingLower) {
      const remainingUpper = remainingLower + width;
      if (remainingLower <= 0 && tail[i] <= remainingUpper) return truth;
      if (remainingUpper < 0 || remainingLower > tail[i]) return -truth;
      const previous = cache[i].get(remainingLower);
      if (previous !== undefined) return previous;
      const {literal,weight} = terms[i];
      const high = build(i + 1, remainingLower - weight);
      const low = build(i + 1, remainingLower);
      const node = choose(literal, high, low);
      cache[i].set(remainingLower, node);
      return node;
    }
    emit([build(0, lower)]);
  }

  return {requireInterval, statistics: () => ({gates,clauses})};
}

if (typeof module !== "undefined") module.exports = {makeWeightedIntervals};
