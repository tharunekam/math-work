#!/usr/bin/env node
import assert from 'node:assert/strict';

const N = 210768;
const D = 13173;
const infinity = null;

function finiteCurve(p) {
  const mod = x => ((x % p) + p) % p;
  function inverse(x) {
    assert.notEqual(mod(x), 0);
    for (let k = 1; k < p; k++) if (mod(k*x) === 1) return k;
    throw Error('not invertible');
  }
  const points = [infinity], squares = new Set();
  for (let y = 0; y < p; y++) squares.add(mod(y*y));
  for (let x = 0; x < p; x++)
    for (let y = 0; y < p; y++)
      if (mod(y*y-x**3-mod(D)**2) === 0) points.push([x,y]);
  function plus(P,Q) {
    if (P === infinity) return Q;
    if (Q === infinity) return P;
    const [x,y] = P, [u,v] = Q;
    if (x === u && mod(y+v) === 0) return infinity;
    const slope = x === u ? mod(3*x*x*inverse(2*y)) : mod((v-y)*inverse(u-x));
    const h = mod(slope*slope-x-u);
    return [h,mod(slope*(x-h)-y)];
  }
  function order(P) {
    let Q = infinity;
    for (let n = 1; n <= points.length; n++) {
      Q = plus(Q,P);
      if (Q === infinity) return n;
    }
    throw Error('point order exceeded group order');
  }
  const G1 = [mod(78),mod(13191)], T = [0,mod(D)];
  const G2 = p === 71 ? infinity :
    [mod(mod(2581635)*inverse(5041)),mod(mod(6279741978)*inverse(357911))];
  const same = (P,Q) => JSON.stringify(P) === JSON.stringify(Q);
  for (const P of [G1, G2, T]) assert(points.some(Q => same(P,Q)));
  function eligible(P) {
    assert.equal(p%3,2); // The mathematical valuation argument excludes infinity here.
    if (P === infinity) return false;
    const [X,Y] = P;
    const squareZ = mod(36*X+3);
    for (let z = 0; z < p; z++) {
      if (mod(z*z) !== squareZ) continue;
      const L = mod(squareZ+27*mod(N)**2-4);
      if (z === 0 || L === 0) return true; // Both indeterminate charts are retained.
      const denom = mod(2*z*squareZ*L);
      const q = mod(mod(864*Y-18*z+4*z*squareZ)*inverse(denom));
      if (squares.has(mod((4*q-1)*inverse(3)))) return true;
    }
    return false;
  }
  return {points,plus,order,G1,G2,T,same,eligible};
}

const eligibility = [23,71].map(p => {
  const E = finiteCurve(p);
  const allowed = E.points.filter(E.eligible).map(P => ({P,order:E.order(P)}));
  const orders = [...new Set(allowed.map(row => row.order))].sort((x,y) => x-y);
  assert.deepEqual(orders,p === 23 ? [3,24] : [12,36,72]);
  const generatorOrders = [E.G1,E.G2,E.T].map(E.order);
  assert.deepEqual(generatorOrders,p === 23 ? [12,3,3] : [4,1,3]);
  assert.equal(E.points.length,p+1);
  return {p,cardinality:E.points.length,generators:[E.G1,E.G2,E.T],generatorOrders,orders,allowed};
});

const E = finiteCurve(31);
const representatives = [E.G1,E.G2,E.plus(E.G1,E.G2)];
const doubles = E.points.map(P => E.plus(P,P));
for (const P of representatives) assert(!doubles.some(Q => E.same(P,Q)));
assert.deepEqual(representatives,[[16,16],[27,23],[13,0]]);
console.log(JSON.stringify({eligibility,independence:{p:31,representatives,cardinality:E.points.length,
                            distinctDoubles:new Set(doubles.map(P => JSON.stringify(P))).size}},null,2));
