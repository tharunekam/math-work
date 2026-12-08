"use strict";
const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const { extended, seed } = require("../replay-rank-five-2p50.cjs");
const wide = fs.readFileSync(path.join(__dirname, "../wide-fixed-rank-tail.cjs"), "utf8");
const oldFloor = "const rFloor=1n<<48n";
if (wide.split(oldFloor).length !== 2) throw Error("incompatible original forest model");
const strengthened = wide.replace(oldFloor, "const rFloor=1n<<50n").split("module.exports")[0];
const { makeWideTail, lowerForPrefix } = Function(strengthened + "\nreturn { makeWideTail, lowerForPrefix }")();

function collectRows() {
    const result = {};
    for (let lo = 0; lo < seed.kept.length; lo += 12) {
        const z = extended.boundedExtension(seed.kept.slice(lo,lo+12), 19, 2**50-1);
        for (const row of z.survivors) (result[row.length] ??= []).push(row);
    }
    return result;
}

function classify(rows, start, stop, model, deficit, digest) {
    const result = [];
    for (let i = start; i < stop; ++i) {
        const row = rows[i];
        let low;
        try { low = deficit(row, 5); }
        catch (err) {
            if (err.message !== "nonpositive deficit") throw err;
            result.push({i, decision:"unresolved-correction"});
            continue;
        }
        const vals = new Map();
        function upper(k) {
            if (!vals.has(k)) vals.set(k, model.bound(row, (1n << BigInt(k)) - 1n).upper);
            return vals.get(k);
        }
        // Each retained cutoff is checked directly. Bisection only selects a candidate cutoff.
        if (upper(50) < low) {
            result.push({i, decision:"excluded", lower:String(low), upper:String(upper(50))});
            continue;
        }
        let left = 51, right = 57;
        while (right <= 82 && upper(right) >= low) {
            left = right + 1;
            right = Math.min(83, right + 5);
            if (right === 83 && left <= 82) right = 82;
        }
        if (right > 82) {
            result.push({i, decision:"unresolved-range", lower:String(low), upper82:String(upper(82))});
            continue;
        }
        while (left < right) {
            const mid = Math.floor((left+right)/2);
            if (upper(mid) < low) right = mid;
            else left = mid+1;
        }
        if (upper(left) >= low) throw Error("uncertified cutoff");
        result.push({i,decision:"forced",cutPower:left,lower:String(low),upper:String(upper(left))});
    }
    return {start,stop,rows:rows.length,
        rowSha256:digest(rows.slice(start,stop).map(r=>r.join(",")).join("\n")+"\n"),
        results:result};
}
module.exports = {collectRows, classify};
if (require.main === module) {
    const [length, start, stop] = process.argv.slice(2).map(Number);
    const rows = collectRows()[length];
    if (![14,15,16,17].includes(length) || !Number.isInteger(start) || !Number.isInteger(stop)
        || start < 0 || stop > rows.length || start >= stop) throw Error("invalid row interval");
    const model = makeWideTail({rank:5, minRRoot:2**56});
    const sha = s=>crypto.createHash("sha256").update(s).digest("hex");
    console.log(JSON.stringify(classify(rows,start,stop,model,lowerForPrefix,sha), null, 2));
}
