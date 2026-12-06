/** Reflect the positive odd sites of an even interval and permute every branch residue. */
export function reflectedProfile(row, length) {
  if (!Number.isSafeInteger(length) || length <= 0 || length % 2 || row.profile[0] !== 0) {
    throw new Error("the odd-site reflection requires an even interval and the fixed even class");
  }
  function mirror(node) {
    if (Object.hasOwn(node, "prime")) {
      const p = node.prime;
      if (!Number.isSafeInteger(p) || p > length || node.children.length !== p) {
        throw new Error("invalid residue split");
      }
      return {prime: p, children: Array.from({length: p}, (_, r) => mirror(node.children[(length - r) % p]))};
    }
    if (node.type !== "weights") throw new Error("unknown proof node");
    const sites = node.sites.map(([site, weight]) => {
      if (site <= 0 || site >= length || site % 2 !== 1) throw new Error("site outside odd reflection domain");
      return [length - site, weight];
    });
    sites.sort((a, b) => a[0] - b[0]);
    return {type: "weights", sites};
  }
  const [, b, c] = row.profile;
  return {profile: [0, (length - b) % 3, (length - c) % 5], tree: mirror(row.tree)};
}
