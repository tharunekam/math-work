import {sources} from './verify.mjs';
function sqrt(n){if(n<2n)return n;let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const b=(a+n/a)>>1n;if(b>=a)return a;a=b;}}
let triples=0,quadruples=0,threeDistinct=0,fourHaveThree=0;
for(const s of sources)for(let mask=0;mask<32;mask++){const H=s.heights.filter((_,i)=>(mask>>i)&1).map(BigInt);if(H.length<3||H.length>4)continue;const reps=[];for(const h of H)if(!reps.some(k=>{const x=h*k,r=sqrt(x);return r*r===x;}))reps.push(h);if(H.length===3){triples++;if(reps.length>=3)threeDistinct++;}else{quadruples++;if(reps.length>=3)fourHaveThree++;}}
if(triples!==120||quadruples!==60||threeDistinct!==111||fourHaveThree!==60)throw Error('squareclass mismatch');
console.log(JSON.stringify({triples,quadruples,threeDistinct,fourHaveThree}));
