'use strict';
const {repeatedRank} = require('./repeated-boundary-rank.cjs');

function run() {
  let tested = 0;
  for (let code = 0; code < 7 ** 4; code++) {
    let serial = code;
    const domains = Array.from({length:4}, () => {
      const mask = serial % 7 + 1;
      serial = Math.floor(serial / 7);
      return mask;
    });
    for (let minimum = 1; minimum <= 4; minimum++) {
      const supported = Array(4).fill(0);
      let solutions = 0;
      for (let word = 0; word < 3 ** 4; word++) {
        let rest = word;
        const values = Array.from({length:4}, () => {
          const rank = rest % 3;
          rest = Math.floor(rest / 3);
          return rank;
        });
        if (!values.every((rank,edge) => domains[edge] & (1 << rank))) continue;
        const largestCount = Math.max(...[0,1,2].map(rank =>
          values.filter(value => value === rank).length));
        if (largestCount < minimum) continue;
        solutions++;
        values.forEach((rank,edge) => { supported[edge] |= 1 << rank; });
      }
      const actual = domains.slice();
      const result = repeatedRank(actual,[0,1,2,3],minimum);
      if (result.ok !== (solutions > 0) ||
          result.ok && actual.some((mask,edge) => mask !== supported[edge])) {
        throw Error('rank supports differ from exhaustive assignment supports');
      }
      tested++;
    }
  }
  return {domainCountCases:tested,edgeCount:4,rankCount:3,
    minimumCounts:[1,2,3,4],exactArcSupports:true};
}
module.exports = {run};
if (require.main === module) console.log(JSON.stringify(run()));
