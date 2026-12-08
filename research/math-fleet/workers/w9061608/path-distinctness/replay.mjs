import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

const [directory] = process.argv.slice(2);
if (!directory) throw Error('usage: node replay.mjs W402_COMPLETE');
const base = pathToFileURL(resolve(directory, 'direct') + '/');
const { verifyDirect } = await import(new URL('verify.mjs', base));
const { expandBank } = await import(new URL('packed/permutations.mjs', base));
const { unpackWire } = await import(new URL('packed/wire.mjs', base));

function comparePaths(order, wire, bank, verify) {
  const receipt = {order, physicalPaths:0, ordinalComparisons:0, maskProbes:0,
    adjacentDuplicatesRejected:0, headTailDuplicatesRejected:0, emptyAccepted:0,
    preoccupiedVerticesRejected:0};
  function scan(path, occupied = 0) {
    let seen = occupied;
    for (const v of path) {
      if (seen & (1 << v)) return false;
      seen |= 1 << v;
    }
    return true;
  }
  function literal(path) {
    for (let i=0;i<path.length;i++) {
      for (let j=i+1;j<path.length;j++) {
        receipt.ordinalComparisons++;
        if(path[i]===path[j])return false;
      }
    }
    return true;
  }
  verify(order,wire,bank,{pivot(event,pivot,rows,marks,paths) {
    for(const path of paths) {
      if(path.length!==order || !literal(path) || !scan(path))throw Error('an archived path is not simple');
      receipt.physicalPaths++;receipt.maskProbes+=path.length;
      const copy=path.slice();
      for(let j=1;j<path.length;j++) {
        copy[j]=copy[j-1];
        if(scan(copy))throw Error('unnoticed adjacent repetition');
        receipt.adjacentDuplicatesRejected++;
        copy[j]=path[j];
      }
      copy[copy.length-1]=copy[0];
      if(scan(copy))throw Error('unnoticed repeated endpoint');
      receipt.headTailDuplicatesRejected++;
      for(const v of path){
        if(scan(path,1<<v)) throw Error('unnoticed preoccupied vertex');
        receipt.preoccupiedVerticesRejected++;
      }
    }
  }});
  if(!scan([]))throw Error('empty path');
  receipt.emptyAccepted++;
  return receipt;
}

const orders = [];
for (let order = 3; order <= 21; order++) {
  const name = 'packed/order' + String(order).padStart(2, '0') + '.json';
  const packed = JSON.parse(readFileSync(new URL(name, base)));
  const wire = unpackWire(Buffer.from(packed.wire, 'base64'));
  const bank = expandBank(order, Buffer.from(packed.bank, 'base64'));
  orders.push(comparePaths(order, wire, bank, verifyDirect));
}
const totals = Object.fromEntries(Object.keys(orders[0]).filter(k => k !== 'order')
  .map(k => [k, orders.reduce((n, r) => n + r[k], 0)]));
console.log(JSON.stringify({totals, orders}, null, 2));
