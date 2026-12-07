import assert from 'node:assert/strict';
import {heightBounds,integerPoints} from './arithmetic.mjs';
import {capIntegers} from './logarithms.mjs';

const saturation=heightBounds();
const archimedean=capIntegers();
assert.deepEqual(archimedean.tiers.map(r=>r.bound),['120','21','16']);
const points=integerPoints(archimedean.max);
assert.deepEqual(points.points.map(p=>p[0]),['0','3','33','43','49','64','75','99','129','528','1419']);
assert.deepEqual(points.parameters,[['4','27']]);
console.log(JSON.stringify({saturation,archimedean,points},null,2));
