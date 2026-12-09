import {readFileSync} from 'node:fs';
function auditBoundaryWitnesses(lean) {
  const matches = lean.match(/def masks : List \(ℕ × ℕ\) := \[([^\]]+)\]/);
  const bank = lean.match(/private def families : List \(ℕ × ℕ × ℕ\) :=\s*\[([\s\S]*?)\]/);
  if (!matches || !bank) throw Error("missing original mask or family table");
  const masks = [...matches[1].matchAll(/\((\d+),(\d+)\)/g)].map(([,qText,maskText]) => {
    const q=Number(qText), bits=BigInt(maskText);
    const allowed=Array.from({length:q}, (_,i) => Boolean((bits>>BigInt((278460*i+1)%q))&1n));
    return {q, allowed, density:allowed.filter(Boolean).length/q};
  }).sort((a,b)=>a.density-b.density);
  const families=[...bank[1].matchAll(/\((\d+),(\d+),(\d+)\)/g)].map(m=>m.slice(1).map(BigInt));
  if (masks.length!==25 || families.length!==859) throw Error("unexpected source bank size");
  const bound=10n**17n, lower=10n**15n, modulus=278460n;
  const firstIndex=Number((lower-1n)/modulus+1n), lastIndex=Number((bound-1n)/modulus);
  if (!Number.isSafeInteger(firstIndex)||!Number.isSafeInteger(lastIndex)) throw Error("unsafe index");
  function scan(start, delta) {
    for (let k=start;k>=firstIndex&&k<=lastIndex;k+=delta) {
      if (!masks.every(({q,allowed})=>allowed[k%q])) continue;
      const p=modulus*BigInt(k)+1n;
      const hits=families.filter(([a,d,f])=>f>0n&&a>0n&&d>0n&&(5n*a*a*d+1n)%f===0n&&(p+f)%(5n*a*d)===0n);
      if (!hits.length) throw Error("masked value has no supported witness");
      const [a,d,f]=hits.reduce((left,right)=>left[2]<=right[2]?left:right);
      const e=(5n*a*a*d+1n)/f, v=(p+f)/(5n*a*d), h=v*e-a;
      const x=a*v*d, y=h*v*d, z=a*h*d*p;
      if (!(lower<p && p<=bound && 0n<x && x<y && y<z && 5n*x*y*z===p*(x*y+x*z+y*z) &&
          5n*x-p===f && 5n*x<=3n*p && x%v===0n && x%a===0n && (v+p*a)%f===0n))
        throw Error("invalid ordered denominator or divisor identity");
      return {k, p:String(p), skipped_residue_candidates:Math.abs(k-start),matching_families:hits.length,
        family:[a,d,f].map(String), denominators:[x,y,z].map(String), divisors:[v,a].map(String)};
    }
    throw Error("no masked candidate");
  }
  return {proof_blob:"4ad8376080b3ef3fe8676209c38dd35a551238f7",masks:masks.length,
    families:families.length,first:scan(firstIndex,1),last:scan(lastIndex,-1)};
}

console.log(JSON.stringify(auditBoundaryWitnesses(readFileSync(process.argv[2], 'utf8')), null, 2));
