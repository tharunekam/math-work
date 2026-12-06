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
import {certifiedCapacity} from "./integer-complement-capacity.mjs";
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

const vectorBanks = new Map();

function archivedWeights(parity, conductor, receipt) {
    const folder = path.join(directory, "weighted-witness-vectors");
    const filename = parity+"-"+conductor+"-"+receipt.hash+".json";
    const individual = path.join(folder,filename);
    let saved;
    if (fs.existsSync(individual)) {
        saved=JSON.parse(fs.readFileSync(individual,"utf8"));
    } else {
        const {3:a,5:b,7:c}=receipt.fixed;
        const index=Math.floor((35*a+7*b+c)/10);
        const bankName=path.join(folder,"banks",parity+"-"+conductor+"-"+index+".json");
        if (!vectorBanks.has(bankName)) {
            const bank=fs.existsSync(bankName)?JSON.parse(fs.readFileSync(bankName,"utf8")):{};
            vectorBanks.set(bankName,bank);
        }
        saved=vectorBanks.get(bankName)[receipt.hash];
        if (!saved) return null;
    }
    const bytes=Buffer.from(saved.weights,"base64");
    if (saved.format!=="u16le" || saved.hash!==receipt.hash || saved.count!==receipt.N
        || saved.p!==parity || saved.M!==conductor || bytes.length!==2*receipt.N) {
        throw Error("bad saved integer certificate");
    }
    return Uint32Array.from({length:receipt.N},(_,i)=>bytes.readUInt16LE(2*i));
}

function replayLeaf(model, receipt) {
    const matrix = restrict(model, receipt.fixed);
    if (receipt.free !== matrix.w || receipt.N !== matrix.N || receipt.columns !== matrix.C.length) {
        throw Error("residual matrix mismatch");
    }
    const params = receipt.search ?? {rounds:18,groupLimit:12000};
    const fixedWeights=archivedWeights(p,m,receipt);
    let candidate = fixedWeights ? {H:fixedWeights} : optimizer(matrix, {...params,noavg:true});
    let audit = certifiedCapacity(matrix, candidate.H, params.groupLimit);
    if (!fixedWeights && audit.capacity >= audit.total) {
        for (const [eta,tau] of [[0.18,0.004],[0.22,0.003],[0.15,0.002],[0.24,0.006],[0.12,0.009]]) {
            const rounds=Math.max(96,(params.rounds??18)*2);
            const trial=optimizer(matrix,{...params,rounds,eta,tau,noavg:true});
            const checked=certifiedCapacity(matrix,trial.H,params.groupLimit);
            if (checked.capacity < checked.total) {
                candidate=trial;
                audit=checked;
                break;
            }
        }
    }
    let hash = 2166136261;
    let largest = 0;
    for (const weight of candidate.H) {
        hash = Math.imul(hash ^ weight, 16777619) >>> 0;
        largest = Math.max(largest, weight);
    }
    const minimum = Math.ceil((audit.total-audit.capacity)/largest);
    const original = hash === receipt.hash && largest === receipt.maxWeight
        && audit.total === receipt.total && audit.capacity === receipt.capacity
        && minimum === receipt.minSurvivors;
    if (fixedWeights && !original) throw Error("stored original integer certificate disagrees with its complete receipt");
    if (!fixedWeights && (audit.capacity !== candidate.capacity || audit.total !== candidate.total)) {
        throw Error("independent integer capacity disagrees with the generated certificate");
    }
    if (audit.capacity >= audit.total || !Number.isSafeInteger(minimum) || minimum < 1) {
        throw Error("nonseparating reconstructed certificate "+JSON.stringify({fixed:receipt.fixed,
            hash, originalHash:receipt.hash,total:audit.total,capacity:audit.capacity}));
    }
    if (!original && process.env.W47_REQUIRE_ORIGINAL_FINGERPRINT === "1") {
        throw Error("different original weight fingerprint "+JSON.stringify({fixed:receipt.fixed,
            hash,originalHash:receipt.hash,total:audit.total,capacity:audit.capacity,
            originalTotal:receipt.total,originalCapacity:receipt.capacity}));
    }
    return {original,minimum,hash,total:audit.total,capacity:audit.capacity};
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
let leaves = 0, minimum = Infinity, originalFingerprints = 0;
const regenerated = [];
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
            const check = replayLeaf(matrix,item);
            if (check.original) originalFingerprints++;
            else regenerated.push({fixed:item.fixed,archivedWeightHash:item.hash,...check});
            minimum = Math.min(minimum,check.minimum);
            leaves++;
        }
    }
}
if (seen.size!==end-start) throw Error("missing primary assignment");
console.log(JSON.stringify({p,M:m,start,end,samples:rows.length,leaves,min_survivors:minimum,originalFingerprints,regenerated}));
