#!/usr/bin/env node
import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {prepare, restrict, optimizer} from "./optimize-weighted-groups.mjs";
function orderedGrid(p){const F=[0n,1n];for(let i=2;i<=320;i++)F.push(F[i-1]+F[i-2]);const seen=new Set,old=[],extra=[];
 function append(smax,tmax,dst){for(let s=2;s<=smax;s++)for(let t=2;t<=tmax;t++){const parity=Number(F[s]%2n+F[t]%2n);if(!parity||parity%2===p)continue;const v=F[s]+F[t]**2n;if(!seen.has(v)){seen.add(v);dst.push(v);}}}
 append(214,108,old);append(320,164,extra);let state=(714309+17*p)>>>0;
 for(let i=extra.length-1;i>0;i--){state=(Math.imul(1664525,state)+1013904223)>>>0;let j=state%(i+1);[extra[i],extra[j]]=[extra[j],extra[i]];}
 return {V:old.concat(extra),old:old.length};}
/**
 * Replace each array entry by the sum of entries that differ from its
 * coordinate in every dimension. The one-axis transforms commute.
 */
function complementTransform(values, dimensions) {
    let stride = 1;
    for (let axis = dimensions.length - 1; axis >= 0; axis--) {
        const width = dimensions[axis];
        const blockWidth = stride * width;
        for (let start = 0; start < values.length; start += blockWidth) {
            for (let offset = 0; offset < stride; offset++) {
                let sum = 0;
                for (let k = 0; k < width; k++) sum += values[start + offset + k * stride];
                for (let k = 0; k < width; k++) {
                    const i = start + offset + k * stride;
                    values[i] = sum - values[i];
                }
            }
        }
        stride = blockWidth;
    }
}

function cellIndex(row, columns) {
    let index = 0;
    for (const column of columns) index = index * column.width + column.L[row];
    return index;
}

function certifiedCapacity(matrix, weights, maximumGroupSize = 12000) {
    const sorted = Array.from(weights).sort((a,b) => a-b);
    const total = sorted.reduce((sum,value) => sum + value, 0);
    if (!Number.isSafeInteger(total)) throw Error("unsafe integer total");
    const firstWildcard = Math.max(0, sorted.length - matrix.w);
    let capacity = sorted.slice(firstWildcard).reduce((sum,value) => sum + value, 0);

    for (let j = 0; j < matrix.C.length;) {
        const group = [matrix.C[j++]];
        let cells = group[0].width;
        while (group.length < 3 && j < matrix.C.length
               && cells * matrix.C[j].width <= maximumGroupSize) {
            const next = matrix.C[j++];
            group.push(next);
            cells *= next.width;
        }
        const missed = new Float64Array(cells);
        for (let i = 0; i < weights.length; i++) missed[cellIndex(i, group)] += weights[i];
        complementTransform(missed, group.map(column => column.width));
        let leastMissed = total;
        for (const value of missed) leastMissed = Math.min(leastMissed, value);
        capacity += total - leastMissed;
    }
    if (!Number.isSafeInteger(capacity)) throw Error("unsafe integer capacity");
    return {total, capacity};
}
function verifyFixedAssignments(leaves, primary, remainingPrimes) {
    const trie = {children: new Map(), terminal: false};
    for (const leaf of leaves) {
        for (const [prime, value] of Object.entries(primary)) {
            if (leaf.fixed[prime] !== value) throw Error("incorrect primary residue");
        }
        let node = trie;
        let depth = 0;
        while (depth < remainingPrimes.length && Object.hasOwn(leaf.fixed, remainingPrimes[depth])) {
            if (node.terminal) throw Error("leaf overlaps its descendant");
            const prime = remainingPrimes[depth++];
            const residue = leaf.fixed[prime];
            if (!Number.isInteger(residue) || residue < 0 || residue >= prime) throw Error("invalid residue");
            if (!node.children.has(residue)) node.children.set(residue, {children:new Map(),terminal:false});
            node = node.children.get(residue);
        }
        if (Object.keys(leaf.fixed).length !== 3 + depth || node.children.size || node.terminal) {
            throw Error("unexpected prime, overlapping leaves, or duplicate leaf");
        }
        node.terminal = true;
    }
    function check(node, depth) {
        if (node.terminal) return;
        const prime = remainingPrimes[depth];
        if (node.children.size !== prime) throw Error("incomplete residue split");
        for (let a = 0; a < prime; a++) {
            if (!node.children.has(a)) throw Error("unrepresented residue");
            check(node.children.get(a), depth+1);
        }
    }
    check(trie, 0);
}

function replayLeaf(model, receipt) {
    const matrix = restrict(model, receipt.fixed);
    if (receipt.free !== matrix.w || receipt.N !== matrix.N || receipt.columns !== matrix.C.length) {
        throw Error("residual matrix mismatch");
    }
    const params = receipt.search ?? {rounds:18,groupLimit:12000};
    const candidate = optimizer(matrix, {...params,noavg:true});
    const audit = certifiedCapacity(matrix, candidate.H, params.groupLimit);
    let hash = 2166136261;
    let largest = 0;
    for (const weight of candidate.H) {
        hash = Math.imul(hash ^ weight, 16777619) >>> 0;
        largest = Math.max(largest, weight);
    }
    if (hash !== receipt.hash || largest !== receipt.maxWeight
        || audit.total !== receipt.total || audit.capacity !== receipt.capacity
        || audit.capacity >= audit.total
        || Math.ceil((audit.total-audit.capacity)/largest) !== receipt.minSurvivors) {
        throw Error("integer capacity or weights mismatch");
    }
}

const directory = path.dirname(fileURLToPath(import.meta.url));
const read = file => JSON.parse(fs.readFileSync(path.join(directory,file), "utf8"));
const [mArg,pArg,startArg,endArg] = process.argv.slice(2);
const m = Number(mArg), p = Number(pArg), start = Number(startArg??0), end = Number(endArg??105);
const model = read("weight11-hard-sector-input.json")[p+"-"+m];
if (!model || !Number.isInteger(start) || !Number.isInteger(end) || start<0 || end>105 || start>=end) {
    throw Error("expected conductor, parity, and optional first and last-exclusive sector");
}
const window = read("weight11-extended-covers.json").windows.find(w => w.parity===p && w.prefix>4608);
const grid = orderedGrid(p);
const discarded = new Set(window.discarded);
const rows = grid.V.slice(0,grid.old+window.prefix).filter((_,i) => !discarded.has(i));
if (rows.length !== window.samples) throw Error("verified sample mismatch");
const matrix = prepare(rows,model.ps,model.w);
const extraPrimes = [11,13,17,19,23].filter(q => matrix.M.has(String(q)));
let leaves = 0, minimum = Infinity;
const seen = new Set();
for (const file of fs.readdirSync(path.join(directory,"dual-certificates"))) {
    if (!file.startsWith(p+"-"+m+"-") && file!==p+"-"+m+".json") continue;
    const data = read("dual-certificates/"+file);
    if (data.p!==p || data.M!==m || data.samples!==rows.length || data.explicit!==model.ps.length ||
        data.wildcards!==model.w || data.branches.length!==data.end-data.start) throw Error("incorrect packet");
    for (let j=0;j<data.branches.length;j++) {
        const index = data.start+j;
        if (index<start || index>=end) continue;
        if (seen.has(index)) throw Error("overlapping packets");
        seen.add(index);
        const primary = {3:Math.floor(index/35),5:Math.floor(index/7)%5,7:index%7};
        const branch = data.branches[j];
        verifyFixedAssignments(branch.leaves, primary, extraPrimes);
        for (const item of branch.leaves) {
            replayLeaf(matrix,item);
            minimum = Math.min(minimum,item.minSurvivors);
            leaves++;
        }
    }
}
if (seen.size!==end-start) throw Error("missing primary assignment");
console.log(JSON.stringify({p,M:m,start,end,samples:rows.length,leaves,min_survivors:minimum}));
