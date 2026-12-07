'use strict';

const {execFileSync}=require('node:child_process');
const path=require('node:path');
const {solve}=require('./moving_signed_deadline_search.js');

function verify(binary) {
  const cases=[
    [5,1,1,[0]], [6,1,2,[0]], [7,1,2,[0,1]], [8,1,2,[0,2,5]],
    [9,1,2,[0,4,7]], [10,1,2,[0,4,7,27]], [11,51,100,[0,4,7,27,32,93]],
    [12,53,100,[0,4,7,27,32,93,137,212,355,500]],
    [15,154,243,[0,4,7,27,32,93,137,212,355,500,667,864]],
    [20,1,1,[0,3,8,26,43,107,161,267,568,601,1071,1464,1810,2646,3333,3767,4543,5415,6610]],
    [20,1,1,[0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582]],
  ];
  const rank20 = [0,3,8,26,43,107,161,267,568,601,1071,1464,1810,2646,3333,3767,4543,5415,6610,7722];
  const singer = [0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826];
  for (const seed of [rank20,singer]) {
    for (const length of [13,16,18]) cases.push([20,1,1,seed.slice(0,length)]);
  }
  return {source:'signed_deadline_gmp.cpp',build:'g++ -O3 -std=c++17 -Wall -Wextra -pedantic -o signed_deadline_gmp signed_deadline_gmp.cpp -lgmpxx -lgmp',
    method:'exact comparison of node count, one-copy candidates, final cutoff and best complete row for both GMP modes against the moving signed BigInt ledger',
    cases:cases.map(([n,p,q,seed])=>{
      const a=solve(seed,[p,q],n);
      const args=[n,p,q,...seed].map(String);
      for(const mode of [[],['--pair-leaves']]) {
        const b=JSON.parse(execFileSync(binary,[...mode,...args],{encoding:'utf8'}));
        for(const key of ['nodes','oneAllowed','price','best']) {
          if(JSON.stringify(a[key])!==JSON.stringify(b[key]))throw Error('mismatch '+[mode,n,p,q,seed,key,a[key],b[key]]);
        }
      }
      return {n,p,q,seed,nodes:a.nodes,oneAllowed:a.oneAllowed,price:a.price,best:a.best};
    })};
}
if(require.main===module){
  const binary=path.resolve(process.argv[2]||'signed_deadline_gmp');
  process.stdout.write(JSON.stringify(verify(binary),null,2)+'\n');
}

