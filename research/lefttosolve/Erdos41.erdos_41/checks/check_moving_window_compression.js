// Exact BigInt regression for the guarded data and colour fields.
// Run with Node via: node check_moving_window_compression.js
"use strict";

function bounds(k) {
  return {
    dataEnd: 2 ** (k * k),
    tagStart: 3 * k * k + 8 * k,
    tagEnd: 3 * (k + 1) * (k + 1) + 8 * (k + 1),
  };
}

function field(x, bits) {
  if (x === 0n) return 0n;
  return x & ((1n << BigInt(bits)) - 1n);
}

function encode(x, tag) {
  let out = 0n, pos = 0, previous = 0;
  for (let k = 0; x !== 0n || tag !== 0n; k++) {
    const b = bounds(k);
    const dataBits = b.dataEnd - previous;
    const tagBits = b.tagEnd - b.tagStart;
    out += field(x, dataBits) << BigInt(pos);
    x >>= BigInt(dataBits);
    pos += dataBits + 2;
    out += field(tag, tagBits) << BigInt(pos);
    tag >>= BigInt(tagBits);
    pos += tagBits + 2;
    previous = b.dataEnd;
  }
  return out;
}

function decodeSum(value) {
  let x = 0n, tag = 0n, previous = 0;
  for (let k = 0; value !== 0n; k++) {
    const b = bounds(k);
    const dataBits = b.dataEnd - previous;
    const tagBits = b.tagEnd - b.tagStart;
    const dataSum = field(value, dataBits + 2);
    value >>= BigInt(dataBits + 2);
    const tagSum = field(value, tagBits + 2);
    value >>= BigInt(tagBits + 2);
    x += dataSum << BigInt(previous);
    tag += tagSum << BigInt(b.tagStart);
    previous = b.dataEnd;
  }
  return [x, tag];
}

function insist(condition, reason) {
  if (!condition) throw new Error(reason);
}

function triples(row, visit) {
  let count = 0;
  for (let i = 0; i < row.length; i++)
    for (let j = i; j < row.length; j++)
      for (let k = j; k < row.length; k++) {
        visit(row[i], row[j], row[k]);
        count++;
      }
  return count;
}

function testDecoder() {
  const exponents = [0, 1, 2, 4, 15, 16, 17, 63, 64, 511, 512];
  const tagExponents = [0, 1, 10, 11, 27, 28, 50, 51];
  const input = [];
  for (const a of exponents)
    for (const b of tagExponents)
      for (const delta of [-1n, 0n, 1n]) {
        const x = (1n << BigInt(a)) + delta;
        const t = (1n << BigInt(b)) + delta;
        input.push([x, t, encode(x, t)]);
      }
  // Deliberately sample repeated entries and both sides of each field boundary.
  let tested = 0;
  for (let i = 0; i < input.length; i++)
    for (let j = 0; j < input.length; j += 7) {
      const third = [i, j, (17*i + 11*j) % input.length];
      for (const k of third) {
        const a=input[i], b=input[j], c=input[k];
        const [x,t] = decodeSum(a[2]+b[2]+c[2]);
        insist(x===a[0]+b[0]+c[0] && t===a[1]+b[1]+c[1], 'carry error');
        tested++;
      }
    }
  return tested;
}

function checkRow(p) {
  const radix = 3*p;
  const row = Array.from({length:p}, (_,i) =>
    BigInt(i + radix*(i*i%p) + radix*radix*(i*i*i%p))).sort((x,y)=>x<y?-1:1);
  const old = new Set(), next = new Set(), raw = new Set();
  const n = triples(row, (a,b,c)=> {
    const v=a+b+c; insist(!old.has(v), 'input is not B3'); old.add(v);
  });
  const blocks=[];
  for (let i=0; i<row.length; i+=5) blocks.push(row.slice(i,i+5));
  const packed=blocks.flatMap((block,j)=>block.map(a=>{
    const data=a-block[0], tag=4n**BigInt(j);
    return {data, tag, out:encode(data,tag)};
  }));
  triples(packed,(a,b,c)=>{
    const s=a.out+b.out+c.out;
    insist(!next.has(s),'output is not B3'); next.add(s);
    const [x,t]=decodeSum(s);
    insist(x===a.data+b.data+c.data && t===a.tag+b.tag+c.tag,'decoding');
    raw.add(x);
  });
  return {sites:p,blocks:blocks.length,sortedTriples:n,
    collisionsAfterTranslationWithoutTags:n-raw.size,distinctPackedTripleSums:next.size};
}

function run() {
  return {arithmetic:"BigInt",threeTermDecoderChecks:testDecoder(),
    rows:[13,23,31].map(checkRow)};
}

console.log(JSON.stringify(run(),null,2));
