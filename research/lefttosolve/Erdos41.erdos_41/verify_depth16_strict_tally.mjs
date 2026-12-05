import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";

function validate(files, hash) {
    const plan = JSON.parse(files["Depth16StrictRequest.json"]);
    const base = "13/20";
    const fail = condition => { if (!condition) throw new Error("invalid rank-16 ledger"); };
    fail(plan.rank === 16 && plan.initial_strict_threshold === base);
    for (const [name, digest] of Object.entries(plan.sources)) fail(hash(files[name]) === digest);
    const before = "constexpr int length = 15;", after = "constexpr int length = 16;";
    fail(files["depth15_seed.cpp"].split(before).length === 2);
    fail(hash(files["depth15_seed.cpp"].replace(before, after)) === plan.generated_cpp_sha256);
    const limits = Array.from({length: 5}, (_, k) => Math.floor((13*(k+1)**3-1)/20));
    const rows = [];
    function visit(prefix) {
        if (prefix.length === 5) { rows.push(prefix); return; }
        for (let x = prefix[prefix.length-1]+1; x <= limits[prefix.length]; ++x) {
            const row = [...prefix, x], sums = new Set();
            for (let k=0; k<row.length; ++k) for (let j=0; j<=k; ++j) for (let i=0; i<=j; ++i)
                sums.add(row[i]+row[j]+row[k]);
            const n = row.length;
            if (sums.size === n*(n+1)*(n+2)/6) visit(row);
        }
    }
    visit([0]);
    fail(rows.length === plan.total && rows.length === 31279);
    const order = rows.map((_, i) => i*plan.stride % rows.length);
    fail(new Set(order).size === rows.length);
    const packed = order.map(i => String.fromCharCode(...rows[i])).join("");
    fail(hash(packed) === plan.pool_sha256);
    const states = [];
    let through = 0;
    for (let i=0; i<4; ++i) {
        const filename = "receipts/depth16-strict-13-20-shard-"+i+".json";
        const text = files[filename], s = JSON.parse(text);
        fail(s.epoch === plan.epoch && s.pool_sha256 === plan.pool_sha256);
        for (const [name,digest] of Object.entries(plan.sources)) fail(s.source_sha256[name] === digest);
        fail(s.range[0] === through && s.range[1] === Math.floor((i+1)*rows.length/4));
        fail(s.range[0] === plan.ranges[i][0] && s.range[1] === plan.ranges[i][1]);
        through = s.range[1];
        fail(s.next_seed === through && s.complete && s.bound === base && s.row === null);
        fail(Number.isSafeInteger(s.visited) && s.visited >= s.range[1]-s.range[0]);
        states.push({file:filename,sha256:hash(text),range:s.range,visited:s.visited,
                     active_seconds:s.active_seconds,compiled_binary_sha256:s.binary_sha256});
    }
    fail(through === rows.length);
    return {scope:"Independent recomputation of the seed pool and collation of the four completed native subtrees.",
            lower_bound:base,rank:16,eligible_prefixes:rows.length,pool_sha256:plan.pool_sha256,
            generated_cpp_sha256:plan.generated_cpp_sha256,states,
            total_visits:states.reduce((s,x)=>s+x.visited,0),strict_witnesses:0};
}

const names=["Depth16StrictRequest.json","depth16_strict.py","depth15_search.py","depth15_hosted.py","depth15_seed.cpp",...Array.from({length:4},(_,i)=>"receipts/depth16-strict-13-20-shard-"+i+".json")];
const files=Object.fromEntries(names.map(n=>[n,readFileSync(new URL(n,import.meta.url),"utf8")]));
console.log(JSON.stringify(validate(files,text=>createHash("sha256").update(text,"utf8").digest("hex")),null,2));
