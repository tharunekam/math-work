// Only the two primary hosts for the conditioned Bose specimen 323 are used.
export function verifyHostQuotient(catalogue, tables) {
  const N = 2187;
  const sums = new Uint16Array(N * N);
  for (let x = 0; x < N; ++x) {
    for (let y = 0; y < N; ++y) {
      sums[x*N+y] = (x+y)%3 + 3*sums[Math.floor(x/3)*N+Math.floor(y/3)];
    }
  }
  const add = (x,y) => sums[x*N+y];
  const neg = Uint16Array.from({length:N}, (_,x) => add(x,x));
  const sub = (x,y) => add(x,neg[y]);
  const dir = x => Math.min(x,neg[x]);
  const dirs = Array.from({length:N-1}, (_,i) => i+1).filter(x => x === dir(x));
  const sorted = xs => [...xs].sort((a,b) => a-b);
  const projectiveLine = (x,y) => sorted([dir(x),dir(y),dir(add(x,y)),dir(sub(x,y))]);
  const host = new Set([0, ...tables[0].flatMap(([d]) => [d,neg[d]])]);
  if (host.size !== 27 || tables[1].some(([d]) => !host.has(d)) ||
      [...host].some(x => [...host].some(y => !host.has(add(x,y)))))
    throw Error('The two vector spaces disagree or fail additive closure.');
  const coset = Uint16Array.from({length:N}, (_,x) => Math.min(...[...host].map(h => add(x,h))));
  const pi = x => Math.min(coset[x],coset[neg[x]]);
  const lines = new Set();
  for (const x of host) if (x && dir(x) === x)
    for (const y of dirs) if (x !== y) lines.add(projectiveLine(x,y).join(','));
  const permitted = new Set();
  for (const table of tables) for (const [d,t] of table) if (t)
    permitted.add([Math.min(dir(d),dir(add(d,t)),dir(sub(d,t))),t].join(','));
  let outside = 0, inside = 0;
  for (const d of dirs) for (let t = 1; t < N; ++t) {
    if (t === d || t === neg[d]) continue;
    const cuts = coset[d] === 0 || coset[t] === 0 || pi(d) === pi(t);
    if (!cuts) continue;
    if (permitted.has([Math.min(dir(d),dir(add(d,t)),dir(sub(d,t))),t].join(','))) continue;
    if (host.has(d)) ++inside; else ++outside;
  }
  const eightPossiblePerLine = lines.size*8 - permitted.size;
  if (inside+outside !== 3*eightPossiblePerLine) throw Error('Line and signed-cell census disagree.');
  const point = (i,up=0) => 3*catalogue.rows[i].reduce((n,d)=>3*n+d,0) +
                              (catalogue.phases[i]+up)%3;
  const quotientNative = new Map();
  for (const [index,[a,b,c]] of catalogue.specification.entries()) {
    const x=point(a), y=point(b), z=point(c,1);
    const original=projectiveLine(sub(x,y),sub(y,z));
    const image=sorted(new Set(original.map(pi)));
    if (image.length === 1 && image[0] === 0) continue;
    if (image.length !== 4 || image.includes(0)) throw Error('Unexpected native projection.');
    const key=image.join(',');
    if (!quotientNative.has(key)) quotientNative.set(key,[]);
    quotientNative.get(key).push(index);
  }
  const fibreCaps = tables.map(table => {
    const holes = new Set(table.filter(([,s]) => !s).map(([d]) => d));
    const bySize = [[]];
    function visit(points, available) {
      (bySize[points.length] ??= []).push(points);
      for (let i=0; i<available.length; ++i) {
        const x=available[i];
        const next=available.slice(i+1).filter(y =>
          !holes.has(dir(sub(x,y))) && !points.includes(neg[add(x,y)]));
        visit([...points,x],next);
      }
    }
    visit([],sorted(host));
    const maxima=bySize.at(-1), model=maxima[0];
    const translates=new Set([...host].map(h => sorted(model.map(x => add(x,h))).join(',')));
    if (!maxima.every(xs => translates.has(xs.join(',')))) throw Error('Multiple maximal shapes.');
    const fiveExtens=bySize[5].map(xs => maxima.filter(ys => xs.every(x => ys.includes(x))).length);
    if (!fiveExtens.every(n => n===1)) throw Error('Five-cap extension not unique.');
    return {shorts:sorted(holes), counts_by_size:bySize.map(xs => xs.length),
            maximal_shape:model, maximum_size:model.length, maximum_translates:translates.size,
            every_five_has_unique_six:true};
  });
  return {host:sorted(host), projective_lines_meeting_host:lines.size,
          allowed_internal_long_orbits:[...permitted].map(s=>s.split(',').map(Number))
              .sort((a,b)=>a[0]-b[0] || a[1]-b[1]),
          absent_long_orbits:eightPossiblePerLine,
          absent_signed_cells:inside+outside, inside_axis_cells:inside, outside_axis_cells:outside,
          projected_native_line_count:quotientNative.size,
          repeated_projected_native_lines:[...quotientNative]
             .filter(([,ids])=>ids.length>1).map(([l,ids])=>[l.split(',').map(Number),ids]),
          quotient_fibre_caps:fibreCaps};
}

if (typeof process !== 'undefined' && process.argv[1] &&
    import.meta.url === (await import('node:url')).pathToFileURL(process.argv[1]).href) {
  const fs = await import('node:fs');
  const assert = await import('node:assert/strict');
  const data = JSON.parse(fs.readFileSync(process.argv[2], 'utf8'));
  assert.deepEqual(verifyHostQuotient(data.catalogue, data.primary_tables), data.result);
  console.log(JSON.stringify({verified:true, absent_long_orbits:data.result.absent_long_orbits,
    maximum_external_short_axes_per_fibre:data.result.quotient_fibre_caps.map(x=>x.maximum_size)}));
}
