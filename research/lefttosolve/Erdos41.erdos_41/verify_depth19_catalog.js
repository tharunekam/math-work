'use strict';
// node verify_depth19_catalog.js
const row=[0,3,18,26,43,107,161,263,653,904,995,1586,2022,2378,3181,3578,4419,5048,6202];
const ledger=new Map();
for(let i=0;i<row.length;i++) for(let j=i;j<row.length;j++) for(let k=j;k<row.length;k++) {
  const s=row[i]+row[j]+row[k];
  if(ledger.has(s)) throw Error('duplicate '+s+' '+ledger.get(s)+' '+[i,j,k]);
  ledger.set(s,[i,j,k]);
}
const tight=[];
for(let i=0;i<row.length;i++) {
  if(i && row[i]<=row[i-1]) throw Error('order');
  const lhs=3375*row[i], rhs=3181*(i+1)**3;
  if(lhs>rhs) throw Error('price');
  if(lhs===rhs)tight.push(i+1);
}
console.log(JSON.stringify({rank:row.length,distinctTripleSums:ledger.size,tight}));
