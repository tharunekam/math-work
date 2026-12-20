function integerRoot(n) { if (n<2n) return n; let upper=1n<<BigInt(Math.ceil(n.toString(2).length/2)); while(true){const next=(upper+n/upper)/2n;if(next>=upper)return upper;upper=next;} }
function verifyEndpoints(){
 let windows=0;let endpointTests=0;let minSupply=null;let largestBitLength=0;
 for(let k=100000n;k<=200000n;k++){
   const sq=k*k, w=BigInt((k+1n).toString(2).length), radicand=2n*sq*sq, root=integerRoot(radicand);
   const L=root-sq-8n*w,D=root-sq-24n*w;
   if(root*root>radicand || (root+1n)*(root+1n)<=radicand)throw Error('irrational floor');
   const logStage=sq+3n*k,logLast=(k+1n)*(k+1n)+3n*(k+1n)-1n;
   if(integerRoot(logStage)!==k+1n||integerRoot(logLast)!==k+2n)throw Error('window length');
   if((1n<<w)>2n*(k+1n)|| (1n<<w)<=k+1n)throw Error('binary width');
   if(10n*k+70010n>L || L-D!==16n*w)throw Error('supply or deletion');
   const margin=L-10n*k-70010n;if(minSupply===null||margin<minSupply)minSupply=margin;
   for(const e of [logStage,logStage+1n,(k+2n)*(k+2n),logLast+1n]){
     const A=L-2n+8n*w+3n;
     if((A+sq)*(A+sq)<=2n*sq*sq)throw Error('universal exponent cost failed');
     if(e-sq<3n*k||e-sq>5n*k+4n)throw Error('phase coefficient failed');
     endpointTests++;
   }
   largestBitLength=Math.max(largestBitLength,Number(w));windows++;
 }
 return {first_height:100000,last_height:200000,windows,stage_boundary_and_transition_points:endpointTests,minimum_prime_supply_exponent_margin:minSupply.toString(),maximum_height_bit_length:largestBitLength};
}
console.log(JSON.stringify(verifyEndpoints(), null, 2))
