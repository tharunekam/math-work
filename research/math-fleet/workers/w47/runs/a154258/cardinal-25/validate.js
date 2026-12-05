'use strict';
const {generate,search} = require('./finite-cover.js');
function direct(height, parity, budget, cap, thresholds) {
    const fib = [1, 2];
    while (fib.at(-1) < height) fib.push(fib.at(-1) + fib.at(-2));
    const shifts = [...new Set(fib.flatMap(s => fib.filter(t => s+t*t <= height &&
        (s%2 || t%2) && (s+t*t)%2 !== parity).map(t => s+t*t)))];
    const groups = [];
    for (let q=3; q<=Math.max(...shifts)-Math.min(...shifts); q+=2) {
        let composite = false;
        for (let d=2; d*d<=q; d++) if (q%d===0) { composite=true; break; }
        if (composite) continue;
        const classes = new Map();
        shifts.forEach((v,i) => {const r=v%q; classes.set(r,(classes.get(r)||0n)|(1n<<BigInt(i)));});
        groups.push([q,[...classes.values()]]);
    }
    function popcount(v) {let n=0; while(v){v&=v-1n;n++;} return n;}
    function recurse(i,k,active,used) {
        if (popcount(active)<=k*cap) return true;
        if (!k || i===groups.length) return false;
        if (recurse(i+1,k,active,used)) return true;
        const [q,classes]=groups[i];
        const next=used.map((n,j) => n+Number(q<thresholds[j]));
        if (next.some((n,j) => n>Math.max(0,budget-(3-j)))) return false;
        return classes.some(c => popcount(active&c)>cap && recurse(i+1,k-1,active&~c,next));
    }
    return recurse(0,budget,(1n<<BigInt(shifts.length))-1n,[0,0,0]);
}
let positive=0, negative=0;
for (const height of [35,75,130]) for (const parity of [0,1]) for (const fallback of [1,2,3]) {
    const data=generate(height,parity,fallback);
    for (let k=0;k<8;k++) for (const t of [[5,11,19],[7,13,29],[157,503,2309]]) {
        const target=direct(height,parity,k,fallback,t);
        for (const weighted of [false,true]) {
            if (search(data,k,t,[],weighted).feasible!==target) throw Error('Search disagrees with direct recursion');
        }
        target?positive++:negative++;
    }
}
console.log(JSON.stringify({cases:positive+negative,positive,negative,plain:true,weighted:true}));
