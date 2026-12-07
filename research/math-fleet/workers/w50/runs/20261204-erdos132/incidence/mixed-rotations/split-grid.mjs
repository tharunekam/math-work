import { splitField } from './split-field.mjs';
import { fastStars } from './split-core.mjs';
const orders = [30,60,66,78,90,102,114,126,138,198,234,294];
console.log(JSON.stringify(orders.map(m => fastStars(m, 9, splitField)), null, 2));
