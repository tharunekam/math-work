// Generate connected families of physical simplex rows up to ground relabeling.
// Usage: node order10_row_families.cjs ROW_SIZE GROUND ORDER > families.txt
"use strict";
const [size, ground, order] = process.argv.slice(2).map(Number);
if (!(size >= 2 && size <= 4 && ground >= size && ground <= 14 && order >= 2 && order <= 15)) {
    throw Error("Expected row size 2–4, at most 14 vertices and order 2–15");
}
function bits(mask) {
    const indices = [];
    for (; mask; mask &= mask - 1) indices.push(31 - Math.clz32(mask & -mask));
    return indices;
}
function degree(mask) {
    let count = 0;
    for (; mask; mask &= mask - 1) ++count;
    return count;
}
function union(rows) {
    return rows.reduce((total, row) => total | row, 0);
}
function nextPermutation(items, start, end) {
    let pivot = end - 2;
    while (pivot >= start && items[pivot] >= items[pivot + 1]) --pivot;
    if (pivot >= start) {
        let successor = end - 1;
        while (items[successor] <= items[pivot]) --successor;
        [items[pivot], items[successor]] = [items[successor], items[pivot]];
    }
    for (let l = Math.max(pivot + 1, start), r = end - 1; l < r; ++l, --r) {
        [items[l], items[r]] = [items[r], items[l]];
    }
    return pivot >= start;
}
function canonical(rows) {
    const n = 32 - Math.clz32(union(rows));
    const occurrences = Array(n).fill(0);
    const pair = Array.from({length:n}, () => Array(n).fill(0));
    for (const row of rows) {
        const members = bits(row);
        for (const v of members) {
            ++occurrences[v];
            for (const w of members) if (w !== v) ++pair[v][w];
        }
    }
    const signatures = occurrences.map((k,v) =>
        String.fromCharCode(65 + k, ...pair[v].sort((a,b) => a-b).map(x => 65 + x)));
    const ord = Array.from({length:n}, (_,i) => i).sort((a,b) =>
        signatures[a] < signatures[b] ? -1 : signatures[a] > signatures[b] ? 1 : a-b);
    const groups = [];
    const rowSet = new Set(rows);
    function interchangeable(u, v) {
        const a = 1 << u, b = 1 << v;
        return rows.every(row => !!(a & row) === !!(b & row) || rowSet.has(row ^ a ^ b));
    }
    function refresh(g) {
        const used = g.bags.map(() => 0);
        for (let i = 0; i < g.arrangement.length; ++i) {
            const bag = g.arrangement[i];
            ord[g.start + i] = g.bags[bag][used[bag]++];
        }
    }
    for (let i = 0; i < n;) {
        let j = i + 1;
        while (j < n && signatures[ord[i]] === signatures[ord[j]]) ++j;
        if (j - i > 1) {
            const bags = [];
            for (const vertex of ord.slice(i,j)) {
                const bag = bags.find(block => interchangeable(block[0], vertex));
                if (bag) bag.push(vertex); else bags.push([vertex]);
            }
            const arrangement = bags.flatMap((bag,k) => bag.map(() => k));
            const g = {start:i, bags, arrangement};
            refresh(g);
            if (bags.length > 1) groups.push(g);
        }
        i = j;
    }
    let best;
    do {
        const perm = Array(n);
        for (let i=0; i<n; ++i) perm[ord[i]] = 1 << i;
        const image = rows.map(row => {
            let value=0;
            for (; row; row &= row-1) value |= perm[31-Math.clz32(row & -row)];
            return value;
        }).sort((a,b) => a-b);
        const encoding = String.fromCharCode(...image.map(x => 512+x));
        if (best === undefined || encoding < best) best = encoding;
    } while (groups.some(g => {
        const grew = nextPermutation(g.arrangement, 0, g.arrangement.length);
        refresh(g);
        return grew;
    }));
    return best;
}
function candidates(rows, last) {
    const used = union(rows);
    // Connected growth introduces at most one fresh label.
    const available = ((used << 1) | 1) & ((1 << ground)-1);
    const extra = new Set();
    if (!last) {
        for (const row of rows) {
            for (const lost of bits(row)) for (const gained of bits(available & ~row))
                extra.add((row ^ (1 << lost)) | (1 << gained));
        }
    } else {
        // A nonsparse final row uses at least two columns, each containing another row.
        for (let i=0; i<rows.length; ++i) for (let j=0; j<i; ++j) {
            const a=rows[i], b=rows[j], shared=a&b, diff=degree(a & ~b);
            if (diff === 1) {
                for (const v of bits(available & ~(a|b))) extra.add(shared | (1<<v));
            } else if (diff === 2) {
                for (const x of bits(a & ~b)) for (const y of bits(b & ~a))
                    extra.add(shared | (1<<x) | (1<<y));
            }
        }
    }
    for (const row of rows) extra.delete(row);
    return extra;
}
function viable(rows) {
    const columns = new Map();
    for (let i=0; i<rows.length; ++i) for (let j=0; j<i; ++j) {
        if (degree(rows[i]^rows[j]) !== 2) continue;
        const col = rows[i] | rows[j];
        columns.set(col, (columns.get(col) || 0) | (1<<i) | (1<<j));
    }
    if (columns.size < rows.length) return false;
    let once=0, twice=0;
    for (const incidence of columns.values()) {
        twice |= once & incidence;
        once |= incidence;
    }
    return twice === (1<<rows.length)-1;
}
function decode(key) {
    return Array.from(key, c => c.charCodeAt(0)-512);
}
let previous = new Set([canonical([(1<<size)-1])]);
for (let k=2; k<=order; ++k) {
    const next = new Set();
    let trials=0;
    for (const key of previous) {
        const rows = decode(key);
        for (const row of candidates(rows, k===order)) {
            rows.push(row);
            if (k !== order || viable(rows)) {
                ++trials;
                next.add(canonical(rows));
            }
            rows.pop();
        }
    }
    console.error("order", k, "accepted presentations", trials, "row types", next.size);
    previous=next;
}
const lines=Array.from(previous, key => decode(key).join(" "));
process.stdout.write(lines.join("\n")+"\n");
