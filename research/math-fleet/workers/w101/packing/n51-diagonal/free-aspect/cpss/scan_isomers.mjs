import {readFileSync} from "node:fs";
import {pathToFileURL} from "node:url";
import {edgeSystem,allLifts} from "../../signed_squared_square_lifts.mjs";

function decode(row) {
  const [n, width, height, ...sizes] = row.data;
  if (width !== height || n !== sizes.length) throw Error("Bad source dimensions: " + row.id);
  const skyline = Array(width).fill(0), tiles = [];
  for (const k of sizes) {
    const y = Math.min(...skyline), x = skyline.indexOf(y);
    if (!Number.isSafeInteger(k) || k < 1 || x+k > width || y+k > width ||
        skyline.slice(x,x+k).some(v => v !== y)) throw Error("Bad squared-square tiling: " + row.id);
    for (let j=x; j<x+k; ++j) skyline[j] += k;
    tiles.push([k,x,y,k,k]);
  }
  if (skyline.some(v => v !== height)) throw Error("Incomplete squared square: " + row.id);
  return {side:width, tiles};
}

function fourCorners(tiles) {
  const occurrences = new Map();
  for (const [,x,y,w,h] of tiles) for (const dx of [0,w]) for (const dy of [0,h]) {
    const point = [x+dx,y+dy].join(",");
    occurrences.set(point, 1 + (occurrences.get(point) || 0));
  }
  return [...occurrences].filter(([,n]) => n === 4).map(([point]) => point).sort();
}

// Equations 0 and 1 set the two frame origins to zero. Equation 2
// fixes width minus height. Each following tile has odd width minus height.
function parityCircuit(tiles, system, excess) {
  const {ids, bound, coord} = system;
  const eq = [[[bound[0]],0], [[bound[1]],0], [[bound[2],bound[3]],excess % 2]];
  for (let j=0; j<tiles.length; j++) eq.push([ids.slice(4*j,4*j+4),1]);
  const basis = new Map();
  for (const [i,[cols, bit]] of eq.entries()) {
    let row = 0n, used = 1n << BigInt(i), rhs = bit;
    for (const c of cols) row ^= 1n << BigInt(c);
    while (row) {
      const pivot = row & -row, prev = basis.get(pivot);
      if (!prev) break;
      row ^= prev.row; used ^= prev.used; rhs ^= prev.rhs;
    }
    if (row) basis.set(row & -row, {row,used,rhs});
    if (!row && rhs) {
      const cancel = Array(coord.length).fill(0);
      let total = 0;
      for (const [k,[axes,value]] of eq.entries()) if ((used >> BigInt(k)) & 1n) {
        for (const v of axes) cancel[v] ^= 1;
        total ^= value;
      }
      if (cancel.some(Boolean) || total !== 1) throw Error("Invalid parity certificate");
      return used.toString(16);
    }
  }
  return null;
}

function scan(row, limit, excess, mode) {
  const {side,tiles} = decode(row), corners = fourCorners(tiles), systems = [];
  for (let index=0; index<2**corners.length; ++index) {
    const joins = new Map(corners.map((point,j) => [point,(index>>j)&1]));
    const parity = parityCircuit(tiles,edgeSystem(side,tiles,joins),excess);
    const system = {index,parity};
    if (!parity && mode === "lifts") {
      const r=allLifts(side,tiles,limit,excess,joins);
      Object.assign(system,{status:r.status,signed:r.signed,checked:r.checked,valid:r.valid});
      if(r.out?.size) system.boards=[...r.out].map(([mask,[width,rectangles,certificate]]) =>
        ({mask,width,height:width+excess,rectangles,certificate}));
    }
    systems.push(system);
  }
  return {id:row.id,corners,systems};
}

export {decode, fourCorners, parityCircuit, scan};

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [mode="parity", first="24", last="27", height="0", cap="256", start="0", end="1000000"] = process.argv.slice(2);
  const args = [first,last,height,cap,start,end].map(Number);
  if (!["parity","lifts"].includes(mode) || args.some(v => !Number.isSafeInteger(v) || v<0) ||
      ![0,1,2].includes(args[2]) || args[3]<1 || args[0]>args[1] || args[4]>args[5]) {
    throw Error("Usage: node scan_isomers.mjs [parity|lifts] [firstOrder] [lastOrder] [excess] [labelLimit] [startRow] [endRowExclusive]");
  }
  const data = JSON.parse(readFileSync(new URL("./published-isomers-24-27.json",import.meta.url),"utf8"));
  for (let order=args[0];order<=args[1];++order) {
    const group=data.orders[order];
    if (!group || group.expected !== group.records.length) throw Error("Missing order: "+order);
    for (const row of group.records.slice(args[4],args[5])) console.log(JSON.stringify(scan(row,args[3],args[2],mode)));
  }
}
