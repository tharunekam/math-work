'use strict';
function verify(input){
  const width=160,mask=(1n<<160n)-1n;
  const tick=s=>(s^((s<<1n)|(s<<2n)))&mask;
  const bits=input.states.map(h=>BigInt('0x'+h));
  if(input.half_size-input.base_time!==bits.length-1)throw Error('time difference');
  for(let k=1;k<bits.length;k++)if(tick(bits[k-1])!==bits[k])throw Error('initial steps');
  let v=bits.at(-1),j=0;
  for(;2*j+1<width;j++){
    if((v>>BigInt(2*j+1))&1n)break;
    v=tick(v);
  }
  if(2*j+1>=width || j!==input.first_failed_gate || 2*j+1!==input.physical_bit || v.toString(16)!==input.first_failed_row)throw Error('failed gate');
  return {half_size:input.half_size,first_failed_gate:j,physical_bit:2*j+1,unique_positive_agreement_through:2*input.next_half_size-1};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(verify(JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'))),null,2));
