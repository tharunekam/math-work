import { splitField } from '../split-field.mjs';
import { fastStars } from '../split-core.mjs';
import { dyadicSupport } from '../dyadic-direction.mjs';
const orders = [450,540,600];
console.log(JSON.stringify(orders.map(m => fastStars(m, 10, splitField, dyadicSupport)), null, 2));
