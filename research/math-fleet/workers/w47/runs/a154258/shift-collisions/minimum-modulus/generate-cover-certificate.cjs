"use strict";

function bitCount32(value) {
  let x = value >>> 0;
  x -= (x >>> 1) & 0x55555555;
  x = (x & 0x33333333) + ((x >>> 2) & 0x33333333);
  return Math.imul((x + (x >>> 4)) & 0x0f0f0f0f, 0x01010101) >>> 24;
}

function prepareProfiles(profiles) {
  const width = Math.ceil(profiles.N / 32);
  const choices = profiles.options.map((option, index) => {
    let bits = BigInt("0x" + option.m);
    const words = [];
    for (let word = 0; word < width; word++) {
      words.push(Number(bits & 0xffffffffn) | 0);
      bits >>= 32n;
    }
    return { index, label: option.label, words };
  });
  const universe = Array(width).fill(-1);
  if (profiles.N % 32) universe[width - 1] = 2 ** (profiles.N % 32) - 1;
  return { choices, universe };
}

function coveredCount(universe, choice) {
  let count = 0;
  for (let word = 0; word < universe.length; word++) {
    count += bitCount32(universe[word] & choice.words[word]);
  }
  return count;
}

function capacityCertificate(universe, budget, allowed) {
  const maxima = new Map();
  const counted = allowed.map(choice => {
    const count = coveredCount(universe, choice);
    maxima.set(choice.label, Math.max(maxima.get(choice.label) || 0, count));
    return { choice, count };
  });
  const capacities = [...maxima.values()].sort((a, b) => b - a);
  const threshold = Math.max(2, capacities[budget ? budget - 1 : 0] || 0);
  const weights = [...maxima.entries()]
    .filter(([, capacity]) => capacity > threshold)
    .map(([label, capacity]) => [label, capacity - threshold])
    .sort((a, b) => a[0] - b[0]);
  const bound = threshold * budget + weights.reduce((sum, [, weight]) => sum + weight, 0);
  return { threshold, weights, bound, counted };
}

function buildCertificate(profiles, budget) {
  const prepared = prepareProfiles(profiles);
  const nodes = [];
  let searchCalls = 0;
  let capacityLeaves = 0;

  function appendCapacity(universe, choicesLeft, capacity, remaining) {
    const index = nodes.length;
    nodes.push({
      kind: "capacity",
      threshold: capacity.threshold,
      weights: capacity.weights,
      bound: capacity.bound,
      remaining,
      budget: choicesLeft
    });
    capacityLeaves++;
    return index;
  }

  function search(universe, choicesLeft, allowed) {
    searchCalls++;
    const remaining = universe.reduce((sum, word) => sum + bitCount32(word), 0);
    if (remaining <= 2 * choicesLeft) throw Error("The weakened covering model has a cover");
    const capacity = capacityCertificate(universe, choicesLeft, allowed);
    if (capacity.bound < remaining) {
      return appendCapacity(universe, choicesLeft, capacity, remaining);
    }

    const candidates = capacity.counted
      .filter(entry => entry.count * choicesLeft >= remaining)
      .sort((a, b) => b.count - a.count || a.choice.index - b.choice.index);
    const inclusions = [];
    let remainingAllowed = allowed;
    for (const { choice } of candidates) {
      const afterSelection = universe.map((word, index) => word & ~choice.words[index]);
      const selectedAllowed = remainingAllowed.filter(other => other.label !== choice.label);
      const included = search(afterSelection, choicesLeft - 1, selectedAllowed);
      inclusions.push({ choice: choice.index, included });
      remainingAllowed = remainingAllowed.filter(other => other.index !== choice.index);
    }

    const finalCapacity = capacityCertificate(universe, choicesLeft, remainingAllowed);
    if (finalCapacity.bound >= remaining) throw Error("The exclusion tail has no valid capacity cut");
    let excluded = appendCapacity(universe, choicesLeft, finalCapacity, remaining);
    for (let index = inclusions.length - 1; index >= 0; index--) {
      const branch = inclusions[index];
      const parent = nodes.length;
      nodes.push({ kind: "branch", choice: branch.choice, included: branch.included, excluded });
      excluded = parent;
    }
    return excluded;
  }

  const root = search(prepared.universe, budget, prepared.choices);
  return {
    format: "finite-cover-binary-v1",
    sample: profiles.N,
    options: profiles.options.length,
    budget,
    root,
    nodes,
    statistics: { search_calls: searchCalls, capacity_leaves: capacityLeaves,
      branch_nodes: nodes.length - capacityLeaves, total_nodes: nodes.length }
  };
}

/* This verifier follows only the two proof rules. It does not use search ordering. */
function verifyCertificate(profiles, certificate) {
  const prepared = prepareProfiles(profiles);
  const seen = new Set();
  let checkedCapacities = 0;
  let checkedBranches = 0;

  function check(index, universe, budget, allowed) {
    if (!Number.isSafeInteger(index) || index < 0 || index >= certificate.nodes.length) {
      throw Error("Invalid node reference");
    }
    if (seen.has(index)) throw Error("The certificate reuses a node under another state");
    seen.add(index);
    const node = certificate.nodes[index];
    if (node.kind === "capacity") {
      if (!Number.isSafeInteger(node.threshold) || node.threshold < 2) throw Error("Invalid threshold");
      const weights = new Map();
      for (const [label, weight] of node.weights) {
        if (weights.has(label) || !Number.isSafeInteger(weight) || weight < 0) {
          throw Error("Invalid label weight");
        }
        weights.set(label, weight);
      }
      const liveLabels = new Set();
      for (const choice of allowed) {
        liveLabels.add(choice.label);
        const capacity = coveredCount(universe, choice);
        if (capacity > node.threshold + (weights.get(choice.label) || 0)) {
          throw Error("Profile exceeds its declared capacity");
        }
      }
      let bound = node.threshold * budget;
      for (const label of liveLabels) bound += weights.get(label) || 0;
      const remaining = universe.reduce((sum, word) => sum + bitCount32(word), 0);
      if (bound >= remaining || node.bound !== bound || node.remaining !== remaining ||
          node.budget !== budget) throw Error("Invalid capacity conclusion");
      checkedCapacities++;
      return;
    }
    if (node.kind !== "branch" || budget < 1) throw Error("Invalid binary branch");
    const choice = allowed.find(candidate => candidate.index === node.choice);
    if (!choice || node.included >= index || node.excluded >= index) throw Error("Invalid child order");
    check(node.included, universe.map((word, position) => word & ~choice.words[position]),
      budget - 1, allowed.filter(other => other.label !== choice.label));
    check(node.excluded, universe, budget, allowed.filter(other => other.index !== choice.index));
    checkedBranches++;
  }

  if (certificate.sample !== profiles.N || certificate.options !== profiles.options.length) {
    throw Error("Certificate input shape mismatch");
  }
  check(certificate.root, prepared.universe, certificate.budget, prepared.choices);
  if (seen.size !== certificate.nodes.length) throw Error("Unreachable certificate node");
  return { checked_nodes: seen.size, checked_capacity_leaves: checkedCapacities,
    checked_binary_branches: checkedBranches, accepted: true };
}

module.exports = { buildCertificate, verifyCertificate };

if (require.main === module) {
  const fs = require("node:fs");
  const { mixedProfiles } = require("./verify-ten-mixed-factors.cjs");
  const profiles = mixedProfiles(192, 3000);
  const certificate = buildCertificate(profiles, 9);
  const verification = verifyCertificate(profiles, certificate);
  fs.writeFileSync(__dirname + "/ten-factor-profiles.json", JSON.stringify(profiles, null, 2) + "\n");
  fs.writeFileSync(__dirname + "/ten-factor-certificate.json", JSON.stringify(certificate, null, 2) + "\n");
  console.log(JSON.stringify({ ...certificate.statistics, verification }, null, 2));
}
