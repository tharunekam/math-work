"use strict";
const { faces, closedLinks } = require("./five_set_all_grounds.cjs");
const n = Number(process.argv[2]);
if (!Number.isInteger(n) || n < 8 || n > 30) throw Error("Expected an integer cap from 8 to 30");
for (let v = 7; v <= Math.floor(5*n/8); v++) {
  const largest = Math.min(Math.floor(5*n/v), faces(v-1,4).length);
  for (const link of closedLinks(v-1,largest)) {
    if (link.length >= 8) console.log(v, ...link);
  }
}
