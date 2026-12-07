function records(initial,last){
let x=BigInt(initial),w=x;const mask=(1n<<64n)-1n,res=[],initialW=x;
for(let t=1,at=1;t<=2**last;t++){
 w=(w^((w<<1n)|(w<<2n)))&mask;
 if(t!==at)continue;
 let delta=w^initialW, first=0;
 if(!delta)first=null; else{while(!(delta&1n)){delta>>=1n;first++;}}
 res.push(first);
 at*=2;
}return res;
}
const pairs = [{"s":17,"initial_physical_bitword":"0x589","least_difference":33},{"s":18,"initial_physical_bitword":"0x589","least_difference":35},{"s":19,"initial_physical_bitword":"0x10000589","least_difference":37},{"s":20,"initial_physical_bitword":"0x10000589","least_difference":39},{"s":21,"initial_physical_bitword":"0x1107","least_difference":41},{"s":22,"initial_physical_bitword":"0x18c1","least_difference":43},{"s":23,"initial_physical_bitword":"0x18c1","least_difference":45}];
for (const p of pairs) { if (records(p.initial_physical_bitword,p.s)[p.s]!==p.least_difference) throw Error('bad witness'); }
console.log(JSON.stringify(pairs,null,2));
