import assert from 'node:assert/strict';
const inputs = [
  {
    "17": "1",
    "19": "9",
    "53": "17",
    "109": "102",
    "2269": "756",
    "3079": "624",
    "4373": "3423",
    "5779": "3",
    "19441": "19440",
    "62650261": "5"
  },
  {
    "17": "0",
    "19": "3",
    "53": "22",
    "109": "6",
    "2269": "2247",
    "3079": "2562",
    "4373": "4369",
    "5779": "14",
    "19441": "2",
    "62650261": "90"
  }
];
const phases = [[[0,2],[2,0],[0,4],[4,0]], [[2,2],[2,4],[4,2],[4,4]]];
const width = 54;
const denominator = 16*width**2;
function inverse(n, p) {
    let a = n, b = p, x = 1n, y = 0n;
    while (b) {
        const quotient = a / b;
        [a,b] = [b,a % b];
        [x,y] = [y,x - quotient*y];
    }
    assert.equal(a, 1n);
    return (x % p + p) % p;
}
for (const parity of [0,1]) {
    let modulus = 2n, target = BigInt(parity);
    const hit = new Uint8Array(denominator);
    const counts = [];
    for (const [key, residue] of Object.entries(inputs[parity])) {
        const p = BigInt(key), r = BigInt(residue);
        const fib = [0n, 1n];
        for (let i=2; i<6*width; i++) fib.push((fib.at(-1)+fib.at(-2)) % p);
        let idx = 0, population = 0, added = 0;
        for (let u=0; u<2; u++) for (let v=0; v<2; v++)
            for (const [a,b] of phases[parity])
                for (let i=0; i<width; i++) for (let j=0; j<width; j++) {
                    const x = fib[(a+3*u)%6+6*i], y = fib[(b+3*v)%6+6*j];
                    if ((x + y*y) % p === r) {
                        population++;
                        if (!hit[idx]) added++;
                        hit[idx] = 1;
                    }
                    idx++;
                }
        assert.equal(idx, denominator);
        target += modulus*((((r-target)%p+p)%p)*inverse(modulus%p, p)%p);
        modulus *= p;
        counts.push([key,residue,population,added]);
    }
    for (const [p,r] of Object.entries(inputs[parity])) assert.equal(target%BigInt(p),BigInt(r));
    assert.equal(target%2n, BigInt(parity));
    const survivors = denominator - hit.reduce((a,b)=>a+b,0);
    assert.equal(survivors,[32140,34020][parity]);
    console.log(JSON.stringify({parity, width, denominator, survivors, modulus:String(modulus),
        target:String(target), counts}));
}
