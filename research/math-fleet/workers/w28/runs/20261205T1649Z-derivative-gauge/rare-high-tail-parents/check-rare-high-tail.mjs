// Exact finite checks of the secondary conditional inequalities.
function assert(ok){if(!ok)throw Error('inequality failed');}
function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
let cells=0;
for(let ib=1;ib<=64;ib++){ // beta=ib/64, lower u endpoint 1/(1+beta/4)
 for(let H=10;H<=300;H+=2){
  const h=BigInt(H),den=64n,beta=BigInt(ib);
  // rA=(1+beta)*h. Test r'=(rA+1)/(1+beta/4)>h at the lower model bound.
  assert(4n*((den+beta)*h+den)>h*(4n*den+beta));
  cells++;
 }
}
const charges=[];
for(const K of [2n,4n,8n,16n,64n,256n]){
 const source=1n,tail=K**3n;
 const discarded=4n*K*source;
 assert(discarded*K*K===4n*tail);
 charges.push({K:String(K),source_fraction:'1/'+tail,discarded_fraction:'4/'+(K*K)});
}
console.log(JSON.stringify({model_height_inequalities:cells,conditional_charge_examples:charges},null,2));
