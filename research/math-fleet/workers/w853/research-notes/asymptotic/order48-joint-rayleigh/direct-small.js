'use strict';
function moves(n,L){const r=[];function swap(a){return [[a,a+1],[a+1,a]];}
 function walk(i,left,list){if(!left){r.push(list);return;}for(let j=i;j<n-1;j++)walk(j+2,left-1,[...list,...swap(j)]);}
 if(![2,4,6].includes(L))throw Error('small energy only');walk(1,L/2,[]);if(L===6)for(let i=1;i<n-2;i++){r.push([[i,i+1],[i+1,i+2],[i+2,i]],[[i,i+2],[i+1,i],[i+2,i+1]]);}
 for(const q of r)if(q.reduce((s,[i,k])=>s+(k-i)**2,0)!==L||new Set(q.map(x=>x[0])).size!==q.length||new Set(q.map(x=>x[1])).size!==q.length)throw Error('invalid moves');
 return r;
}
function run(s,price,ordinary,x){
 const results=[];for(const L of [2,4,6]){const lists=moves(s.n,L);let objectives=0;
 const e={maximize(n,l,fs){if(n!==s.n||l!==L)throw Error('wrong energy');const expected=ordinary.maximize(n,L,fs).best,spots=new Map();
 for(const row of lists)for(const [d,j]of row){const key=d*n+j;if(!spots.has(key))spots.set(key,fs.map(f=>Number(f(d,j))));}
 for(let d=1;d<n;d++)for(const f of fs)if(BigInt(f(d,d))!==0n)throw Error('nonzero stationary cost');
 const top=Array(fs.length).fill(-Infinity);for(const row of lists){const terms=row.map(([d,j])=>spots.get(d*n+j));for(let k=0;k<fs.length;k++){let val=0;for(const a of terms)val+=a[k];if(!Number.isSafeInteger(val))throw Error('unsafe addition');if(val>top[k])top[k]=val;}}
 for(let i=0;i<top.length;i++)if(BigInt(top[i])!==expected[i])throw Error('independent mismatch '+i);objectives+=fs.length;return {best:expected};}};
 for(const side of ['odd','even'])price.price(s,L,e,x[side],side);results.push({L,permutations:lists.length,verifiedObjectives:objectives});
 }return results;
}
module.exports={moves,run};
