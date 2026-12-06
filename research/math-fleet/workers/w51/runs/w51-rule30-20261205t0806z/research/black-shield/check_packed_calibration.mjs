// Independent packed arithmetic replay of the original calibration modules.
const planes=function auditBitPlanes(){let comparisons=0,selectComparisons=0;for(let width=0;width<=12;width++){const plane=(n,j)=>{if(n===0)return 0n;const half=BigInt(2**(n-1));if(j===n-1)return((1n<<half)-1n)<<half;const p=plane(n-1,j);return p|(p<<half);};const all=(1n<<BigInt(2**width))-1n;for(let j=0;j<width+2;j++){const v=plane(width,j);if(v>all)throw Error("plane bound");for(let i=0;i<2**width;i++){if(Number((v>>BigInt(i))&1n)!==((i>>j)&1))throw Error("plane mismatch");comparisons++;}}for(let i=0;i<2**width;i++){const a=plane(width,0),b=plane(width,1),c=plane(width,2),v=c^(a&(b^c));if(Number((v>>BigInt(i))&1n)!==((i&1)?((i>>1)&1):((i>>2)&1)))throw Error("mux mismatch");selectComparisons++;}}return{widths:[0,12],variable_comparisons:comparisons,select_comparisons:selectComparisons,all_passed:true,kernel_verified:false};};
const rows=function replayPackedCalibration(width){
 const cache=new Map(),masks=new Map(),variables=new Map();
 const mask=n=>{if(!masks.has(n))masks.set(n,(1n<<BigInt(2**n))-1n);return masks.get(n);};
 const variable=(n,j)=>{const key=n+","+j;if(variables.has(key))return variables.get(key);let v;if(n===0)v=0n;else if(j===n-1)v=mask(n-1)<<BigInt(2**(n-1));else{const p=variable(n-1,j);v=p|(p<<BigInt(2**(n-1)));}variables.set(key,v);return v;};
 function image(t,j){const key=t+","+j;if(cache.has(key))return cache.get(key);const v=t===0?variable(width,j):(j===0?mask(width):image(t-1,j-1))^(image(t-1,j)|image(t-1,j+1));cache.set(key,v);return v;}
 const first=image(9,0),second=image(9,1),all=mask(width);
 if(first!==0n||second!==all)throw Error("Packed pair failed");
 let comparisons=0;
 for(let k=0;k<128;k++){const w=(Math.imul(k+1,1103515245)+12345)>>>0,a=w%(2**width);let row=BigInt(a);
 for(let t=0;t<=9;t++){for(let j=0;j<12;j++){if(((image(t,j)>>BigInt(a))&1n)!==((row>>BigInt(j))&1n))throw Error("Scalar/packed disagreement");comparisons++;}row=(2n*row+1n)^(row|(row/2n));}}
 return{width,assignments:2**width,first_is_zero:true,second_is_all_ones:true,independent_scalar_comparisons:comparisons,numeral_bytes:2**width/8,kernel_verified:false};
};
console.log(JSON.stringify({planes:planes(),rows:[rows(16),rows(22)]},null,2));
