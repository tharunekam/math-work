import { splitField } from './split-field.mjs';
import { fastStars } from './split-core.mjs';
import { dyadicSupport } from './dyadic-direction.mjs';
const orders = [30, 60, 90, 150];
console.log(JSON.stringify(orders.map(m => fastStars(m, 11, splitField, dyadicSupport)), null, 2));
