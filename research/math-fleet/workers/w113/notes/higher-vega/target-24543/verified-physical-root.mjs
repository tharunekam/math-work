import assert from 'node:assert/strict';
import {blocks} from '../capacity-price-cones/generate-price-forest.mjs';
import {clipPoly} from '../target-22526/replay-positive-cones.mjs';
import {verifyHardPricePacket} from '../target-24542/verify_price_checkpoint.mjs';

export function physicalRootGeometry(poly,seed,adj,index,limit=5000) {
 const code=seed.orbits[index],n=poly.sites.length,owner=code>>n,eligible=code%(2**n);
 assert.ok(Number.isSafeInteger(code)&&index>=0&&seed.target===24543);
 const B=blocks(poly,adj);
 const rows=B.owner(owner).concat(B.choices(owner,1,10).map(([flags,row])=>flags&eligible?row:row.map(v=>-v)),B.fail(owner,eligible));
 return clipPoly(poly,B.base,rows,limit);
}

// The stock checker accepts an internally recomputed exact root-cone vertex table.
// The higher limit changes only the early stop on an intermediate clipping round.
export function verifyPhysicalRoot(root,poly,seed,adj,{allowPending=false}={}) {
 const pack={mask:24543,cores:[root],allowPending};
 if(!root.geometry_limit)return verifyHardPricePacket(pack,poly,seed,adj);
 const limit=root.geometry_limit;
 assert.ok(Number.isSafeInteger(limit)&&limit>=5000&&limit<=32000);
 const code=seed.orbits[root.index];
 assert.equal(code,2**poly.sites.length*root.I+root.U);
 const geometry=physicalRootGeometry(poly,seed,adj,root.index,limit);
 assert.ok(geometry.vertices?.length,'exact stock root clipping exceeded its declared frontier limit');
 return verifyHardPricePacket(pack,poly,seed,adj,{[code]:geometry.vertices});
}
